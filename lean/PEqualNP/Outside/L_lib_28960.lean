import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28960_aux

theorem key (M : List (List ℕ)) (S A B : List ℕ) (h3 : 3 ∈ A) (h6 : 6 ∈ B)
    (hA : ∀ a ∈ A, S.getD a 0 ∈ A) (hB : ∀ b ∈ B, S.getD b 0 ∈ B)
    (hd : ∀ a ∈ A, a ∉ B)
    (hAM : ∀ a ∈ A, S.getD a 0 ∈ M.getD a []) (hBM : ∀ b ∈ B, S.getD b 0 ∈ M.getD b []) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  let f : ℕ → ℕ := fun a => S.getD a 0
  have memA : ∀ i, f^[i] 3 ∈ A := by
    intro i
    induction i with
    | zero => exact h3
    | succ n ih => rw [Function.iterate_succ_apply']; exact hA _ ih
  have memB : ∀ i, f^[i] 6 ∈ B := by
    intro i
    induction i with
    | zero => exact h6
    | succ n ih => rw [Function.iterate_succ_apply']; exact hB _ ih
  refine ⟨fun i => f^[i] 3, fun i => f^[i] 6, rfl, rfl, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · show f^[i+1] 3 ∈ _
      rw [Function.iterate_succ_apply']
      exact hAM _ (memA i)
    · show f^[i+1] 6 ∈ _
      rw [Function.iterate_succ_apply']
      exact hBM _ (memB i)
  · intro i j h
    have h' : f^[i] 3 = f^[j] 6 := h
    exact hd _ (memA i) (by rw [h']; exact memB j)

theorem extra (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ ([[5, 6], [2, 3], [3, 7], [4, 8], [0, 9], [1, 2, 6], [1, 2], [3, 4], [0, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (v : ℕ) (hv : v < 10)
    (h2 : (([[5, 6], [2, 3], [3, 7], [4, 8], [0, 9], [1, 2, 6], [1, 2], [3, 4], [0, 4], [0, 1]] : List (List ℕ)).getD v []).toFinset.card ≤ 2) :
    ∃ w, w ∈ M.getD v [] ∧ w ∉ ([[5, 6], [2, 3], [3, 7], [4, 8], [0, 9], [1, 2, 6], [1, 2], [3, 4], [0, 4], [0, 1]] : List (List ℕ)).getD v [] ∧ w < 10 ∧ w ≠ v := by
  obtain ⟨_, h2', h3⟩ := hM v hv
  by_contra hc
  push_neg at hc
  have hsub : (M.getD v []).toFinset ⊆ (([[5, 6], [2, 3], [3, 7], [4, 8], [0, 9], [1, 2, 6], [1, 2], [3, 4], [0, 4], [0, 1]] : List (List ℕ)).getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    by_contra hn
    exact (h2' w hw).2 (hc w hw hn (h2' w hw).1)
  have := Finset.card_le_card hsub
  omega

theorem main (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ ([[5, 6], [2, 3], [3, 7], [4, 8], [0, 9], [1, 2, 6], [1, 2], [3, 4], [0, 4], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨w0, hw0, hwN0, hwl0, hwv0⟩ := extra M hM 1 (by norm_num) (by decide)
  interval_cases w0
  ·
    obtain ⟨w1, hw1, hwN1, hwl1, hwv1⟩ := extra M hM 0 (by norm_num) (by decide)
    interval_cases w1
    · exact absurd rfl hwv1
    ·
      obtain ⟨w2, hw2, hwN2, hwl2, hwv2⟩ := extra M hM 9 (by norm_num) (by decide)
      interval_cases w2
      · exact absurd hwN2 (by decide)
      · exact absurd hwN2 (by decide)
      ·
        refine key M [1, 3, 7, 8, 9, 0, 2, 4, 0, 2] [0, 1, 3, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact hw1
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [6, 0, 0, 4, 9, 0, 1, 0, 0, 3] [3, 4, 9] [0, 1, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact hw2
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact hw0
          · exact (hM 6 (by norm_num)).1 _ (by decide)
      ·
        refine key M [1, 3, 7, 8, 9, 0, 2, 4, 0, 4] [0, 1, 3, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact hw1
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [1, 3, 7, 8, 9, 2, 2, 4, 0, 5] [0, 1, 3, 8] [2, 4, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact hw1
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [1, 3, 7, 8, 9, 0, 2, 4, 0, 6] [0, 1, 3, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact hw1
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [1, 3, 7, 8, 9, 0, 2, 4, 0, 7] [0, 1, 3, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact hw1
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [6, 0, 0, 4, 9, 0, 1, 0, 4, 8] [3, 4, 8, 9] [0, 1, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
          · exact hw2
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact hw0
          · exact (hM 6 (by norm_num)).1 _ (by decide)
      · exact absurd rfl hwv2
    ·
      obtain ⟨w2, hw2, hwN2, hwl2, hwv2⟩ := extra M hM 9 (by norm_num) (by decide)
      interval_cases w2
      · exact absurd hwN2 (by decide)
      · exact absurd hwN2 (by decide)
      ·
        refine key M [5, 3, 7, 8, 9, 1, 2, 4, 0, 2] [0, 1, 3, 5, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [6, 0, 0, 4, 9, 0, 1, 0, 0, 3] [3, 4, 9] [0, 1, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact hw2
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact hw0
          · exact (hM 6 (by norm_num)).1 _ (by decide)
      ·
        refine key M [5, 3, 7, 8, 9, 1, 2, 4, 0, 4] [0, 1, 3, 5, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [6, 0, 3, 4, 9, 2, 1, 0, 0, 5] [2, 3, 4, 5, 9] [0, 1, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact hw2
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact hw0
          · exact (hM 6 (by norm_num)).1 _ (by decide)
      ·
        refine key M [5, 3, 7, 8, 9, 1, 2, 4, 0, 6] [0, 1, 3, 5, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [5, 3, 7, 8, 9, 1, 2, 4, 0, 7] [0, 1, 3, 5, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [6, 0, 0, 4, 9, 0, 1, 0, 4, 8] [3, 4, 8, 9] [0, 1, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
          · exact hw2
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact hw0
          · exact (hM 6 (by norm_num)).1 _ (by decide)
      · exact absurd rfl hwv2
    ·
      refine key M [3, 2, 7, 8, 9, 0, 1, 4, 0, 1] [0, 3, 8] [1, 2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl
        · exact hw1
        · exact (hM 3 (by norm_num)).1 _ (by decide)
        · exact (hM 8 (by norm_num)).1 _ (by decide)
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact (hM 2 (by norm_num)).1 _ (by decide)
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact (hM 6 (by norm_num)).1 _ (by decide)
        · exact (hM 7 (by norm_num)).1 _ (by decide)
        · exact (hM 9 (by norm_num)).1 _ (by decide)
    ·
      obtain ⟨w2, hw2, hwN2, hwl2, hwv2⟩ := extra M hM 7 (by norm_num) (by decide)
      interval_cases w2
      ·
        refine key M [6, 3, 7, 4, 9, 0, 2, 0, 0, 1] [1, 3, 4, 9] [0, 2, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 9 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [4, 2, 7, 4, 0, 0, 1, 1, 0, 0] [0, 3, 4] [1, 2, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact hw1
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [4, 0, 7, 4, 0, 0, 2, 2, 0, 0] [0, 3, 4] [2, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact hw1
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact hw2
      · exact absurd hwN2 (by decide)
      · exact absurd hwN2 (by decide)
      ·
        refine key M [4, 0, 7, 4, 0, 2, 2, 5, 0, 0] [0, 3, 4] [2, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact hw1
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [4, 0, 7, 4, 0, 0, 2, 6, 0, 0] [0, 3, 4] [2, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact hw1
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact hw2
      · exact absurd rfl hwv2
      ·
        refine key M [6, 3, 7, 4, 9, 0, 2, 8, 0, 1] [1, 3, 4, 9] [0, 2, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 9 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact hw2
          · exact (hM 8 (by norm_num)).1 _ (by decide)
      ·
        refine key M [4, 2, 7, 4, 0, 0, 1, 9, 0, 1] [0, 3, 4] [1, 2, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact hw1
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact hw2
          · exact (hM 9 (by norm_num)).1 _ (by decide)
    · exact absurd hwN1 (by decide)
    · exact absurd hwN1 (by decide)
    ·
      obtain ⟨w2, hw2, hwN2, hwl2, hwv2⟩ := extra M hM 2 (by norm_num) (by decide)
      interval_cases w2
      ·
        refine key M [6, 3, 0, 4, 9, 0, 2, 0, 0, 1] [1, 3, 4, 9] [0, 2, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 9 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact hw2
          · exact (hM 6 (by norm_num)).1 _ (by decide)
      ·
        refine key M [7, 2, 1, 4, 0, 0, 1, 3, 0, 0] [0, 3, 4, 7] [1, 2, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact hw1
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact hw2
          · exact (hM 6 (by norm_num)).1 _ (by decide)
      · exact absurd rfl hwv2
      · exact absurd hwN2 (by decide)
      ·
        refine key M [7, 2, 4, 8, 9, 0, 1, 3, 0, 1] [0, 3, 7, 8] [1, 2, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact hw1
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact hw2
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 9 (by norm_num)).1 _ (by decide)
      ·
        refine key M [7, 0, 5, 4, 0, 2, 2, 3, 0, 0] [0, 3, 4, 7] [2, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact hw1
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact hw2
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
      ·
        refine key M [5, 3, 6, 4, 0, 1, 2, 0, 0, 0] [0, 1, 3, 4, 5] [2, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 5 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl
          · exact hw2
          · exact (hM 6 (by norm_num)).1 _ (by decide)
      · exact absurd hwN2 (by decide)
      ·
        refine key M [6, 3, 8, 4, 9, 0, 2, 0, 0, 1] [1, 3, 4, 9] [0, 2, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 9 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact hw2
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
      ·
        refine key M [7, 2, 9, 4, 0, 0, 1, 3, 0, 1] [0, 3, 4, 7] [1, 2, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact hw1
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact hw2
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 9 (by norm_num)).1 _ (by decide)
    ·
      refine key M [8, 2, 7, 8, 9, 0, 1, 4, 0, 1] [0, 3, 8] [1, 2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl
        · exact hw1
        · exact (hM 3 (by norm_num)).1 _ (by decide)
        · exact (hM 8 (by norm_num)).1 _ (by decide)
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact (hM 2 (by norm_num)).1 _ (by decide)
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact (hM 6 (by norm_num)).1 _ (by decide)
        · exact (hM 7 (by norm_num)).1 _ (by decide)
        · exact (hM 9 (by norm_num)).1 _ (by decide)
    ·
      obtain ⟨w2, hw2, hwN2, hwl2, hwv2⟩ := extra M hM 4 (by norm_num) (by decide)
      interval_cases w2
      · exact absurd hwN2 (by decide)
      ·
        refine key M [9, 2, 7, 8, 1, 0, 1, 4, 0, 0] [0, 3, 8, 9] [1, 2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact hw1
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
          · exact (hM 9 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact hw2
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
      ·
        refine key M [6, 0, 3, 4, 2, 0, 1, 0, 0, 0] [2, 3, 4] [0, 1, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact hw2
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact hw0
          · exact (hM 6 (by norm_num)).1 _ (by decide)
      ·
        refine key M [6, 0, 0, 4, 3, 0, 1, 0, 0, 0] [3, 4] [0, 1, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact hw2
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact hw0
          · exact (hM 6 (by norm_num)).1 _ (by decide)
      · exact absurd rfl hwv2
      ·
        refine key M [6, 0, 3, 4, 5, 2, 1, 0, 0, 0] [2, 3, 4, 5] [0, 1, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact hw2
          · exact (hM 5 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact hw0
          · exact (hM 6 (by norm_num)).1 _ (by decide)
      ·
        refine key M [5, 3, 7, 8, 6, 1, 2, 4, 0, 0] [0, 1, 3, 5, 8] [2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact hw2
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
      ·
        refine key M [6, 0, 0, 4, 7, 0, 1, 3, 0, 0] [3, 4, 7] [0, 1, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact hw2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact hw0
          · exact (hM 6 (by norm_num)).1 _ (by decide)
      ·
        refine key M [6, 0, 0, 4, 8, 0, 1, 0, 4, 0] [3, 4, 8] [0, 1, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact hw2
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact hw0
          · exact (hM 6 (by norm_num)).1 _ (by decide)
      · exact absurd hwN2 (by decide)
  · exact absurd rfl hwv0
  · exact absurd hwN0 (by decide)
  · exact absurd hwN0 (by decide)
  ·
    refine key M [5, 4, 3, 8, 9, 2, 1, 0, 0, 1] [0, 2, 3, 5, 8] [1, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · exact (hM 0 (by norm_num)).1 _ (by decide)
      · exact (hM 2 (by norm_num)).1 _ (by decide)
      · exact (hM 3 (by norm_num)).1 _ (by decide)
      · exact (hM 5 (by norm_num)).1 _ (by decide)
      · exact (hM 8 (by norm_num)).1 _ (by decide)
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl
      · exact hw0
      · exact (hM 4 (by norm_num)).1 _ (by decide)
      · exact (hM 6 (by norm_num)).1 _ (by decide)
      · exact (hM 9 (by norm_num)).1 _ (by decide)
  ·
    obtain ⟨w1, hw1, hwN1, hwl1, hwv1⟩ := extra M hM 0 (by norm_num) (by decide)
    interval_cases w1
    · exact absurd rfl hwv1
    ·
      obtain ⟨w2, hw2, hwN2, hwl2, hwv2⟩ := extra M hM 9 (by norm_num) (by decide)
      interval_cases w2
      · exact absurd hwN2 (by decide)
      · exact absurd hwN2 (by decide)
      ·
        refine key M [1, 3, 7, 8, 9, 0, 2, 4, 0, 2] [0, 1, 3, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact hw1
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [0, 5, 0, 4, 9, 1, 1, 0, 0, 3] [3, 4, 9] [1, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact hw2
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact hw0
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
      ·
        refine key M [1, 3, 7, 8, 9, 0, 2, 4, 0, 4] [0, 1, 3, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact hw1
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [1, 3, 7, 8, 9, 2, 2, 4, 0, 5] [0, 1, 3, 8] [2, 4, 5, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact hw1
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [1, 3, 7, 8, 9, 0, 2, 4, 0, 6] [0, 1, 3, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact hw1
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [1, 3, 7, 8, 9, 0, 2, 4, 0, 7] [0, 1, 3, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact hw1
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [0, 5, 0, 4, 9, 1, 1, 0, 4, 8] [3, 4, 8, 9] [1, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
          · exact hw2
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact hw0
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
      · exact absurd rfl hwv2
    ·
      refine key M [2, 5, 3, 4, 0, 1, 1, 0, 0, 0] [0, 2, 3, 4] [1, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl
        · exact hw1
        · exact (hM 2 (by norm_num)).1 _ (by decide)
        · exact (hM 3 (by norm_num)).1 _ (by decide)
        · exact (hM 4 (by norm_num)).1 _ (by decide)
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl
        · exact hw0
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 6 (by norm_num)).1 _ (by decide)
    ·
      refine key M [3, 5, 0, 4, 0, 1, 1, 0, 0, 0] [0, 3, 4] [1, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl
        · exact hw1
        · exact (hM 3 (by norm_num)).1 _ (by decide)
        · exact (hM 4 (by norm_num)).1 _ (by decide)
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl
        · exact hw0
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 6 (by norm_num)).1 _ (by decide)
    ·
      refine key M [4, 5, 0, 4, 0, 1, 1, 0, 0, 0] [0, 3, 4] [1, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl
        · exact hw1
        · exact (hM 3 (by norm_num)).1 _ (by decide)
        · exact (hM 4 (by norm_num)).1 _ (by decide)
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl
        · exact hw0
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 6 (by norm_num)).1 _ (by decide)
    · exact absurd hwN1 (by decide)
    · exact absurd hwN1 (by decide)
    ·
      refine key M [7, 5, 0, 4, 0, 1, 1, 3, 0, 0] [0, 3, 4, 7] [1, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl
        · exact hw1
        · exact (hM 3 (by norm_num)).1 _ (by decide)
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact (hM 7 (by norm_num)).1 _ (by decide)
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl
        · exact hw0
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 6 (by norm_num)).1 _ (by decide)
    ·
      refine key M [8, 5, 0, 8, 0, 1, 1, 0, 0, 0] [0, 3, 8] [1, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl
        · exact hw1
        · exact (hM 3 (by norm_num)).1 _ (by decide)
        · exact (hM 8 (by norm_num)).1 _ (by decide)
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl
        · exact hw0
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 6 (by norm_num)).1 _ (by decide)
    ·
      refine key M [9, 5, 0, 4, 0, 1, 1, 0, 0, 0] [0, 3, 4, 9] [1, 5, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl
        · exact hw1
        · exact (hM 3 (by norm_num)).1 _ (by decide)
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact (hM 9 (by norm_num)).1 _ (by decide)
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl
        · exact hw0
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 6 (by norm_num)).1 _ (by decide)
  ·
    refine key M [5, 6, 3, 4, 0, 2, 1, 0, 0, 0] [0, 2, 3, 4, 5] [1, 6] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · exact (hM 0 (by norm_num)).1 _ (by decide)
      · exact (hM 2 (by norm_num)).1 _ (by decide)
      · exact (hM 3 (by norm_num)).1 _ (by decide)
      · exact (hM 4 (by norm_num)).1 _ (by decide)
      · exact (hM 5 (by norm_num)).1 _ (by decide)
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl
      · exact hw0
      · exact (hM 6 (by norm_num)).1 _ (by decide)
  ·
    refine key M [5, 7, 3, 8, 9, 2, 1, 4, 0, 1] [0, 2, 3, 5, 8] [1, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · exact (hM 0 (by norm_num)).1 _ (by decide)
      · exact (hM 2 (by norm_num)).1 _ (by decide)
      · exact (hM 3 (by norm_num)).1 _ (by decide)
      · exact (hM 5 (by norm_num)).1 _ (by decide)
      · exact (hM 8 (by norm_num)).1 _ (by decide)
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · exact hw0
      · exact (hM 4 (by norm_num)).1 _ (by decide)
      · exact (hM 6 (by norm_num)).1 _ (by decide)
      · exact (hM 7 (by norm_num)).1 _ (by decide)
      · exact (hM 9 (by norm_num)).1 _ (by decide)
  ·
    obtain ⟨w1, hw1, hwN1, hwl1, hwv1⟩ := extra M hM 7 (by norm_num) (by decide)
    interval_cases w1
    ·
      refine key M [6, 3, 7, 4, 9, 0, 2, 0, 0, 1] [1, 3, 4, 9] [0, 2, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact (hM 3 (by norm_num)).1 _ (by decide)
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact (hM 9 (by norm_num)).1 _ (by decide)
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl
        · exact (hM 0 (by norm_num)).1 _ (by decide)
        · exact (hM 2 (by norm_num)).1 _ (by decide)
        · exact (hM 6 (by norm_num)).1 _ (by decide)
        · exact hw1
    ·
      obtain ⟨w2, hw2, hwN2, hwl2, hwv2⟩ := extra M hM 9 (by norm_num) (by decide)
      interval_cases w2
      · exact absurd hwN2 (by decide)
      · exact absurd hwN2 (by decide)
      ·
        refine key M [5, 3, 7, 8, 9, 1, 2, 4, 0, 2] [0, 1, 3, 5, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [0, 2, 7, 4, 9, 0, 1, 1, 0, 3] [3, 4, 9] [1, 2, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact hw2
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact hw1
      ·
        refine key M [5, 3, 7, 8, 9, 1, 2, 4, 0, 4] [0, 1, 3, 5, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [6, 8, 3, 4, 9, 2, 1, 0, 0, 5] [2, 3, 4, 5, 9] [0, 1, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact hw2
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact hw0
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
      ·
        refine key M [5, 3, 7, 8, 9, 1, 2, 4, 0, 6] [0, 1, 3, 5, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [5, 3, 7, 8, 9, 1, 2, 4, 0, 7] [0, 1, 3, 5, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
          · exact hw2
      ·
        refine key M [0, 2, 7, 4, 9, 0, 1, 1, 4, 8] [3, 4, 8, 9] [1, 2, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 4 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
          · exact hw2
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact hw1
      · exact absurd rfl hwv2
    ·
      refine key M [5, 3, 7, 4, 0, 1, 2, 2, 0, 0] [0, 1, 3, 4, 5] [2, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl
        · exact (hM 0 (by norm_num)).1 _ (by decide)
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact (hM 3 (by norm_num)).1 _ (by decide)
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact (hM 5 (by norm_num)).1 _ (by decide)
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl
        · exact (hM 2 (by norm_num)).1 _ (by decide)
        · exact (hM 6 (by norm_num)).1 _ (by decide)
        · exact hw1
    · exact absurd hwN1 (by decide)
    · exact absurd hwN1 (by decide)
    ·
      refine key M [0, 3, 7, 4, 9, 2, 2, 5, 0, 1] [1, 3, 4, 9] [2, 5, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact (hM 3 (by norm_num)).1 _ (by decide)
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact (hM 9 (by norm_num)).1 _ (by decide)
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl
        · exact (hM 2 (by norm_num)).1 _ (by decide)
        · exact (hM 5 (by norm_num)).1 _ (by decide)
        · exact (hM 6 (by norm_num)).1 _ (by decide)
        · exact hw1
    ·
      refine key M [5, 3, 7, 4, 0, 1, 2, 6, 0, 0] [0, 1, 3, 4, 5] [2, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl
        · exact (hM 0 (by norm_num)).1 _ (by decide)
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact (hM 3 (by norm_num)).1 _ (by decide)
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact (hM 5 (by norm_num)).1 _ (by decide)
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl
        · exact (hM 2 (by norm_num)).1 _ (by decide)
        · exact (hM 6 (by norm_num)).1 _ (by decide)
        · exact hw1
    · exact absurd rfl hwv1
    ·
      refine key M [6, 3, 7, 4, 9, 0, 2, 8, 0, 1] [1, 3, 4, 9] [0, 2, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl
        · exact (hM 1 (by norm_num)).1 _ (by decide)
        · exact (hM 3 (by norm_num)).1 _ (by decide)
        · exact (hM 4 (by norm_num)).1 _ (by decide)
        · exact (hM 9 (by norm_num)).1 _ (by decide)
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl
        · exact (hM 0 (by norm_num)).1 _ (by decide)
        · exact (hM 2 (by norm_num)).1 _ (by decide)
        · exact (hM 6 (by norm_num)).1 _ (by decide)
        · exact hw1
        · exact (hM 8 (by norm_num)).1 _ (by decide)
    ·
      obtain ⟨w2, hw2, hwN2, hwl2, hwv2⟩ := extra M hM 4 (by norm_num) (by decide)
      interval_cases w2
      · exact absurd hwN2 (by decide)
      ·
        refine key M [6, 3, 7, 4, 1, 0, 2, 9, 0, 0] [1, 3, 4] [0, 2, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact hw2
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact hw1
          · exact (hM 9 (by norm_num)).1 _ (by decide)
      ·
        refine key M [6, 8, 3, 4, 2, 0, 1, 0, 0, 0] [2, 3, 4] [0, 1, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact hw2
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact hw0
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
      ·
        refine key M [6, 8, 0, 4, 3, 0, 1, 0, 0, 0] [3, 4] [0, 1, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact hw2
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact hw0
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
      · exact absurd rfl hwv2
      ·
        refine key M [6, 3, 7, 4, 5, 1, 2, 9, 0, 0] [1, 3, 4, 5] [0, 2, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact hw2
          · exact (hM 5 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact hw1
          · exact (hM 9 (by norm_num)).1 _ (by decide)
      ·
        refine key M [5, 3, 7, 8, 6, 1, 2, 4, 0, 0] [0, 1, 3, 5, 8] [2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 1 (by norm_num)).1 _ (by decide)
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact (hM 5 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact hw2
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 7 (by norm_num)).1 _ (by decide)
      ·
        refine key M [6, 8, 0, 4, 7, 0, 1, 3, 0, 0] [3, 4, 7] [0, 1, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact hw2
          · exact (hM 7 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact hw0
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact (hM 8 (by norm_num)).1 _ (by decide)
      ·
        refine key M [6, 0, 7, 4, 8, 0, 2, 9, 4, 0] [3, 4, 8] [0, 2, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl
          · exact (hM 3 (by norm_num)).1 _ (by decide)
          · exact hw2
          · exact (hM 8 (by norm_num)).1 _ (by decide)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl|rfl|rfl|rfl|rfl
          · exact (hM 0 (by norm_num)).1 _ (by decide)
          · exact (hM 2 (by norm_num)).1 _ (by decide)
          · exact (hM 6 (by norm_num)).1 _ (by decide)
          · exact hw1
          · exact (hM 9 (by norm_num)).1 _ (by decide)
      · exact absurd hwN2 (by decide)
  ·
    refine key M [5, 9, 3, 4, 0, 2, 1, 0, 0, 1] [0, 2, 3, 4, 5] [1, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · exact (hM 0 (by norm_num)).1 _ (by decide)
      · exact (hM 2 (by norm_num)).1 _ (by decide)
      · exact (hM 3 (by norm_num)).1 _ (by decide)
      · exact (hM 4 (by norm_num)).1 _ (by decide)
      · exact (hM 5 (by norm_num)).1 _ (by decide)
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl
      · exact hw0
      · exact (hM 6 (by norm_num)).1 _ (by decide)
      · exact (hM 9 (by norm_num)).1 _ (by decide)

end PEqualNP.Outside.L_lib_28960_aux

theorem PEqualNP.Outside.L_lib_28960 : let N : List (List ℕ) := [[5, 6], [2, 3], [3, 7], [4, 8], [0, 9], [1, 2, 6], [1, 2], [3, 4], [0, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28960_aux.main M hM
