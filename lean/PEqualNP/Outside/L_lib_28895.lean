import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28895_aux

def NN : List (List ℕ) := [[2, 6], [0, 2, 6, 7], [4, 7], [2, 5], [5, 8], [1, 9], [3, 7], [3, 8], [3, 9], [1, 3]]

theorem walk (M : List (List ℕ)) (a b : List ℕ) (sa sb : ℕ → ℕ)
    (h1 : 1 ∈ a) (h3 : 3 ∈ b)
    (ha : ∀ v ∈ a, sa v ∈ a ∧ sa v ∈ M.getD v [])
    (hb : ∀ v ∈ b, sb v ∈ b ∧ sb v ∈ M.getD v [])
    (hd : ∀ x ∈ a, x ∉ b) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hpa : ∀ i, sa^[i] 1 ∈ a := by
    intro i
    induction i with
    | zero => exact h1
    | succ n ih => rw [Function.iterate_succ_apply']; exact (ha _ ih).1
  have hqb : ∀ i, sb^[i] 3 ∈ b := by
    intro i
    induction i with
    | zero => exact h3
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hb _ ih).1
  refine ⟨fun i => sa^[i] 1, fun i => sb^[i] 3, rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    exact ⟨(ha _ (hpa i)).2, (hb _ (hqb i)).2⟩
  · intro i j h
    have h' : sa^[i] 1 = sb^[j] 3 := h
    exact hd _ (hpa i) (h' ▸ hqb j)

theorem extra (L : List ℕ) (x y : ℕ) (hx : x ∈ L) (hy : y ∈ L) (hc : 3 ≤ L.toFinset.card) :
    ∃ w ∈ L, w ≠ x ∧ w ≠ y := by
  by_contra h
  push_neg at h
  have hs : L.toFinset ⊆ insert x {y} := by
    intro w hw
    rw [List.mem_toFinset] at hw
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases e : w = x
    · exact Or.inl e
    · exact Or.inr (h w hw e)
  have h1 := Finset.card_le_card hs
  have h2 := Finset.card_insert_le x ({y} : Finset ℕ)
  rw [Finset.card_singleton] at h2
  omega

theorem solve (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have a : ∀ v w : ℕ, v < 10 → w ∈ NN.getD v [] → w ∈ M.getD v [] := by
    intro v w hv hw
    exact (hM v hv).1 w hw
  have f0_2 : 2 ∈ M.getD 0 [] := a 0 2 (by norm_num) (by decide)
  have f0_6 : 6 ∈ M.getD 0 [] := a 0 6 (by norm_num) (by decide)
  have f1_0 : 0 ∈ M.getD 1 [] := a 1 0 (by norm_num) (by decide)
  have f1_2 : 2 ∈ M.getD 1 [] := a 1 2 (by norm_num) (by decide)
  have f1_6 : 6 ∈ M.getD 1 [] := a 1 6 (by norm_num) (by decide)
  have f1_7 : 7 ∈ M.getD 1 [] := a 1 7 (by norm_num) (by decide)
  have f2_4 : 4 ∈ M.getD 2 [] := a 2 4 (by norm_num) (by decide)
  have f2_7 : 7 ∈ M.getD 2 [] := a 2 7 (by norm_num) (by decide)
  have f3_2 : 2 ∈ M.getD 3 [] := a 3 2 (by norm_num) (by decide)
  have f3_5 : 5 ∈ M.getD 3 [] := a 3 5 (by norm_num) (by decide)
  have f4_5 : 5 ∈ M.getD 4 [] := a 4 5 (by norm_num) (by decide)
  have f4_8 : 8 ∈ M.getD 4 [] := a 4 8 (by norm_num) (by decide)
  have f5_1 : 1 ∈ M.getD 5 [] := a 5 1 (by norm_num) (by decide)
  have f5_9 : 9 ∈ M.getD 5 [] := a 5 9 (by norm_num) (by decide)
  have f6_3 : 3 ∈ M.getD 6 [] := a 6 3 (by norm_num) (by decide)
  have f6_7 : 7 ∈ M.getD 6 [] := a 6 7 (by norm_num) (by decide)
  have f7_3 : 3 ∈ M.getD 7 [] := a 7 3 (by norm_num) (by decide)
  have f7_8 : 8 ∈ M.getD 7 [] := a 7 8 (by norm_num) (by decide)
  have f8_3 : 3 ∈ M.getD 8 [] := a 8 3 (by norm_num) (by decide)
  have f8_9 : 9 ∈ M.getD 8 [] := a 8 9 (by norm_num) (by decide)
  have f9_1 : 1 ∈ M.getD 9 [] := a 9 1 (by norm_num) (by decide)
  have f9_3 : 3 ∈ M.getD 9 [] := a 9 3 (by norm_num) (by decide)
  obtain ⟨w0, hw0, hx0, hy0⟩ := extra (M.getD 4 []) 5 8 (a 4 5 (by norm_num) (by decide)) (a 4 8 (by norm_num) (by decide)) (hM 4 (by norm_num)).2.2
  have hb0 := (hM 4 (by norm_num)).2.1 w0 hw0
  rcases (by omega : w0 = 0 ∨ w0 = 1 ∨ w0 = 2 ∨ w0 = 3 ∨ w0 = 6 ∨ w0 = 7 ∨ w0 = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    exact walk M [0, 1, 2, 4] [3, 5, 6, 7, 8, 9] (fun v => [2, 0, 4, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 5, 0, 9, 3, 3, 3, 3].getD v 0) (by decide) (by decide)
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
      (by decide)
  ·
    exact walk M [1, 2, 4] [0, 3, 5, 6, 7, 8, 9] (fun v => [0, 2, 4, 0, 1, 0, 0, 0, 0, 0].getD v 0) (fun v => [6, 0, 0, 5, 0, 9, 3, 3, 3, 3].getD v 0) (by decide) (by decide)
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
      (by decide)
  ·
    exact walk M [1, 2, 4] [0, 3, 5, 6, 7, 8, 9] (fun v => [0, 2, 4, 0, 2, 0, 0, 0, 0, 0].getD v 0) (fun v => [6, 0, 0, 5, 0, 9, 3, 3, 3, 3].getD v 0) (by decide) (by decide)
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
      (by decide)
  ·
    exact walk M [1, 7, 8, 9] [0, 2, 3, 4, 6] (fun v => [0, 7, 0, 0, 0, 0, 0, 8, 9, 1].getD v 0) (fun v => [2, 0, 4, 2, 3, 0, 3, 0, 0, 0].getD v 0) (by decide) (by decide)
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
      (by decide)
  ·
    exact walk M [1, 7, 8, 9] [0, 2, 3, 4, 6] (fun v => [0, 7, 0, 0, 0, 0, 0, 8, 9, 1].getD v 0) (fun v => [2, 0, 4, 2, 6, 0, 3, 0, 0, 0].getD v 0) (by decide) (by decide)
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
      (by decide)
  ·
    obtain ⟨w1, hw1, hx1, hy1⟩ := extra (M.getD 7 []) 3 8 (a 7 3 (by norm_num) (by decide)) (a 7 8 (by norm_num) (by decide)) (hM 7 (by norm_num)).2.2
    have hb1 := (hM 7 (by norm_num)).2.1 w1 hw1
    rcases (by omega : w1 = 0 ∨ w1 = 1 ∨ w1 = 2 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      exact walk M [0, 1, 2, 7] [3, 4, 5, 6, 8, 9] (fun v => [2, 0, 7, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 5, 5, 9, 3, 0, 3, 3].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    ·
      exact walk M [1, 7] [0, 2, 3, 4, 5, 6, 8, 9] (fun v => [0, 7, 0, 0, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [2, 0, 4, 2, 5, 9, 3, 0, 3, 3].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    ·
      exact walk M [1, 2, 7] [0, 3, 4, 5, 6, 8, 9] (fun v => [0, 2, 7, 0, 0, 0, 0, 2, 0, 0].getD v 0) (fun v => [6, 0, 0, 5, 5, 9, 3, 0, 3, 3].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    ·
      exact walk M [1, 4, 7] [0, 3, 5, 6, 8, 9] (fun v => [0, 7, 0, 0, 7, 0, 0, 4, 0, 0].getD v 0) (fun v => [6, 0, 0, 5, 0, 9, 3, 0, 3, 3].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    ·
      exact walk M [1, 5, 7] [0, 2, 3, 4, 6, 8, 9] (fun v => [0, 7, 0, 0, 0, 1, 0, 5, 0, 0].getD v 0) (fun v => [2, 0, 4, 2, 8, 0, 3, 0, 3, 3].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    ·
      exact walk M [1, 6, 7] [0, 2, 3, 4, 5, 8, 9] (fun v => [0, 6, 0, 0, 0, 0, 7, 6, 0, 0].getD v 0) (fun v => [2, 0, 4, 2, 5, 9, 0, 0, 3, 3].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    ·
      exact walk M [1, 7, 9] [0, 2, 3, 4, 6, 8] (fun v => [0, 7, 0, 0, 0, 0, 0, 9, 0, 1].getD v 0) (fun v => [2, 0, 4, 2, 8, 0, 3, 0, 3, 0].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
  ·
    obtain ⟨w1, hw1, hx1, hy1⟩ := extra (M.getD 5 []) 1 9 (a 5 1 (by norm_num) (by decide)) (a 5 9 (by norm_num) (by decide)) (hM 5 (by norm_num)).2.2
    have hb1 := (hM 5 (by norm_num)).2.1 w1 hw1
    rcases (by omega : w1 = 0 ∨ w1 = 2 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 6 ∨ w1 = 7 ∨ w1 = 8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      exact walk M [1, 2, 4, 9] [0, 3, 5, 6, 7, 8] (fun v => [0, 2, 4, 0, 9, 0, 0, 0, 0, 1].getD v 0) (fun v => [6, 0, 0, 5, 0, 0, 3, 3, 3, 0].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    ·
      exact walk M [1, 7, 8, 9] [0, 2, 3, 4, 5, 6] (fun v => [0, 7, 0, 0, 0, 0, 0, 8, 9, 1].getD v 0) (fun v => [2, 0, 4, 2, 5, 2, 3, 0, 0, 0].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    ·
      exact walk M [1, 2, 4, 9] [0, 3, 5, 6, 7, 8] (fun v => [0, 2, 4, 0, 9, 0, 0, 0, 0, 1].getD v 0) (fun v => [6, 0, 0, 5, 0, 3, 3, 3, 3, 0].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    ·
      exact walk M [1, 7, 8, 9] [0, 2, 3, 4, 5, 6] (fun v => [0, 7, 0, 0, 0, 0, 0, 8, 9, 1].getD v 0) (fun v => [2, 0, 4, 2, 5, 4, 3, 0, 0, 0].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    ·
      exact walk M [1, 2, 4, 9] [0, 3, 5, 6, 7, 8] (fun v => [0, 2, 4, 0, 9, 0, 0, 0, 0, 1].getD v 0) (fun v => [6, 0, 0, 5, 0, 6, 3, 3, 3, 0].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    ·
      exact walk M [1, 2, 4, 9] [0, 3, 5, 6, 7, 8] (fun v => [0, 2, 4, 0, 9, 0, 0, 0, 0, 1].getD v 0) (fun v => [6, 0, 0, 5, 0, 7, 3, 3, 3, 0].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    ·
      exact walk M [1, 2, 4, 9] [0, 3, 5, 6, 7, 8] (fun v => [0, 2, 4, 0, 9, 0, 0, 0, 0, 1].getD v 0) (fun v => [6, 0, 0, 5, 0, 8, 3, 3, 3, 0].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)

end PEqualNP.Outside.L_lib_28895_aux

theorem PEqualNP.Outside.L_lib_28895 : let N : List (List ℕ) := [[2, 6], [0, 2, 6, 7], [4, 7], [2, 5], [5, 8], [1, 9], [3, 7], [3, 8], [3, 9], [1, 3]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28895_aux.solve M hM

