import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28740_aux

def NN : List (List ℕ) := [[1, 5], [2, 7], [3, 4], [4, 9], [0, 11], [1, 6], [1, 2], [2, 8], [2, 3], [4, 10], [0, 4], [0, 1]]

theorem leaf (M : List (List ℕ)) (hN : ∀ v : ℕ, v < 12 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (σ A B : List ℕ) (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 [])
    (h : 0 ∈ A ∧ 7 ∈ B ∧ (∀ a ∈ A, σ.getD a 0 ∈ A) ∧ (∀ b ∈ B, σ.getD b 0 ∈ B) ∧
      (∀ a ∈ A, a ∉ B) ∧
      (∀ a ∈ A ++ B, a < 12 ∧ (σ.getD a 0 ∈ NN.getD a [] ∨ (a, σ.getD a 0) ∈ E))) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨h0, h7, hA, hB, hd, hm⟩ := h
  let f : ℕ → ℕ := fun a => σ.getD a 0
  have memA : ∀ i, f^[i] 0 ∈ A := by
    intro i
    induction i with
    | zero => simpa using h0
    | succ n ih => rw [Function.iterate_succ_apply']; exact hA _ ih
  have memB : ∀ i, f^[i] 7 ∈ B := by
    intro i
    induction i with
    | zero => simpa using h7
    | succ n ih => rw [Function.iterate_succ_apply']; exact hB _ ih
  have step : ∀ a ∈ A ++ B, f a ∈ M.getD a [] := by
    intro a ha
    obtain ⟨hlt, h1 | h2⟩ := hm a ha
    · exact hN a hlt _ h1
    · exact hE _ h2
  refine ⟨fun i => f^[i] 0, fun i => f^[i] 7, rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    exact ⟨step _ (List.mem_append_left _ (memA i)), step _ (List.mem_append_right _ (memB i))⟩
  · intro i j hij
    have hb := memB j
    simp only at hij
    rw [← hij] at hb
    exact hd _ (memA i) hb

theorem lenN (v : ℕ) : (NN.getD v []).length ≤ 2 := by
  rcases Nat.lt_or_ge v 12 with h | h
  · interval_cases v <;> decide
  · rw [List.getD_eq_default _ _ (by simp only [NN, List.length_cons, List.length_nil]; omega)]
    simp

theorem extra (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 12 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∀ v : ℕ, v < 12 → ∃ w, w ∈ M.getD v [] ∧ w < 12 ∧ w ≠ v ∧ w ∉ NN.getD v [] := by
  intro v hv
  obtain ⟨_, h2, h3⟩ := hM v hv
  by_contra hc
  have hsub : (M.getD v []).toFinset ⊆ (NN.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    obtain ⟨a, b⟩ := h2 w hw
    by_contra h
    exact hc ⟨w, hw, a, b, h⟩
  have := Finset.card_le_card hsub
  have := List.toFinset_card_le (NN.getD v [])
  have := lenN v
  omega

set_option maxHeartbeats 0 in
theorem br_0 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 12 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hw1 : 0 ∈ M.getD 1 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hN : ∀ v : ℕ, v < 12 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have ex := extra M hM
  obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ex 0 (by norm_num)
  interval_cases w0
  all_goals try (first | exact (hn0 rfl).elim | exact (hN0 (by decide)).elim)
  · -- w0 = 2
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [2, 7, 0, 4, 11, 1, 1, 8, 3, 4, 4, 1] [0, 2] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 0), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 1, 1] [0, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 2), (1, 0), (2, 1), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 2, 0] [0, 1] [7, 2, 3, 9, 10] [(0, 2), (1, 0), (2, 1), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 3, 0] [0, 1] [7, 2, 3, 9, 10] [(0, 2), (1, 0), (2, 1), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 5, 0] [0, 1] [7, 2, 3, 9, 10, 5, 6] [(0, 2), (1, 0), (2, 1), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 6, 0] [0, 1] [7, 2, 3, 9, 10, 6] [(0, 2), (1, 0), (2, 1), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 7, 0] [0, 1] [7, 2, 3, 9, 10] [(0, 2), (1, 0), (2, 1), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 8, 0] [0, 1] [7, 2, 3, 9, 10, 8] [(0, 2), (1, 0), (2, 1), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 9, 0] [0, 1] [7, 2, 3, 9, 10] [(0, 2), (1, 0), (2, 1), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 11, 1] [0, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 2), (1, 0), (2, 1), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [1, 0, 5, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2, 5, 6] [(0, 2), (1, 0), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [1, 0, 6, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2, 6] [(0, 2), (1, 0), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 0, 7, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2] [(0, 2), (1, 0), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 0, 8, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2, 8] [(0, 2), (1, 0), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [2, 7, 9, 4, 11, 1, 1, 8, 3, 10, 0, 1] [0, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 0), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [2, 7, 10, 4, 11, 1, 1, 8, 3, 4, 0, 1] [0, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 0), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [2, 7, 11, 4, 1, 1, 1, 8, 3, 4, 4, 0] [0, 2, 11] [7, 8, 3, 4, 1] [(0, 2), (1, 0), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 0, 3, 4, 2, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4] [(0, 2), (1, 0), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 0, 3, 4, 3, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4] [(0, 2), (1, 0), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 0, 3, 4, 5, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 5, 6] [(0, 2), (1, 0), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 0, 3, 4, 6, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 6] [(0, 2), (1, 0), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 0, 3, 4, 7, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4] [(0, 2), (1, 0), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 0, 3, 4, 8, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 8] [(0, 2), (1, 0), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 0, 3, 4, 9, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 9] [(0, 2), (1, 0), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 0, 3, 4, 10, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 10] [(0, 2), (1, 0), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 3
    exact leaf M hN [3, 2, 4, 9, 11, 1, 1, 2, 2, 10, 0, 1] [0, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 3), (1, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 4
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 0), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      exact leaf M hN [4, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 1] [(0, 4), (1, 0), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [1, 0, 5, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2, 5, 6] [(0, 4), (1, 0), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [1, 0, 6, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2, 6] [(0, 4), (1, 0), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 0, 7, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2] [(0, 4), (1, 0), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 0, 8, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2, 8] [(0, 4), (1, 0), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 0), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 0), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      exact leaf M hN [4, 2, 11, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 11, 1] [(0, 4), (1, 0), (2, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 6
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [6, 7, 0, 4, 11, 1, 2, 8, 3, 4, 4, 1] [0, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 0), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [6, 7, 4, 9, 0, 1, 2, 8, 3, 10, 1, 1] [0, 6, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 6), (1, 0), (2, 1), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 2, 0] [0, 1] [7, 2, 3, 9, 10] [(0, 6), (1, 0), (2, 1), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 3, 0] [0, 1] [7, 2, 3, 9, 10] [(0, 6), (1, 0), (2, 1), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 5, 0] [0, 1] [7, 2, 3, 9, 10, 5, 6] [(0, 6), (1, 0), (2, 1), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 6, 0] [0, 1] [7, 2, 3, 9, 10, 6] [(0, 6), (1, 0), (2, 1), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 7, 0] [0, 1] [7, 2, 3, 9, 10] [(0, 6), (1, 0), (2, 1), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 8, 0] [0, 1] [7, 2, 3, 9, 10, 8] [(0, 6), (1, 0), (2, 1), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 9, 0] [0, 1] [7, 2, 3, 9, 10] [(0, 6), (1, 0), (2, 1), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [6, 7, 4, 9, 0, 1, 2, 8, 3, 10, 11, 1] [0, 6, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 6), (1, 0), (2, 1), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [1, 0, 5, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2, 5, 6] [(0, 6), (1, 0), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [1, 0, 6, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2, 6] [(0, 6), (1, 0), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 0, 7, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2] [(0, 6), (1, 0), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 0, 8, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2, 8] [(0, 6), (1, 0), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [6, 7, 9, 4, 11, 1, 2, 8, 3, 10, 0, 1] [0, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 0), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [6, 7, 10, 4, 11, 1, 2, 8, 3, 4, 0, 1] [0, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 0), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [6, 7, 11, 4, 1, 1, 2, 8, 3, 4, 4, 0] [0, 6, 2, 11] [7, 8, 3, 4, 1] [(0, 6), (1, 0), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 0, 3, 4, 2, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4] [(0, 6), (1, 0), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 0, 3, 4, 3, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4] [(0, 6), (1, 0), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 0, 3, 4, 5, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 5, 6] [(0, 6), (1, 0), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 0, 3, 4, 6, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 6] [(0, 6), (1, 0), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 0, 3, 4, 7, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4] [(0, 6), (1, 0), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 0, 3, 4, 8, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 8] [(0, 6), (1, 0), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 0, 3, 4, 9, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 9] [(0, 6), (1, 0), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 0, 3, 4, 10, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 10] [(0, 6), (1, 0), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 7
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 0), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 1, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 7), (1, 0), (2, 1), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 2, 0] [0, 1] [7, 2, 3, 9, 10] [(0, 7), (1, 0), (2, 1), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 3, 0] [0, 1] [7, 2, 3, 9, 10] [(0, 7), (1, 0), (2, 1), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 5, 0] [0, 1] [7, 2, 3, 9, 10, 5, 6] [(0, 7), (1, 0), (2, 1), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 6, 0] [0, 1] [7, 2, 3, 9, 10, 6] [(0, 7), (1, 0), (2, 1), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 7, 0] [0, 1] [7, 2, 3, 9, 10] [(0, 7), (1, 0), (2, 1), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 8, 0] [0, 1] [7, 2, 3, 9, 10, 8] [(0, 7), (1, 0), (2, 1), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 0, 3, 9, 0, 6, 2, 2, 2, 10, 9, 0] [0, 1] [7, 2, 3, 9, 10] [(0, 7), (1, 0), (2, 1), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 11, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 7), (1, 0), (2, 1), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [1, 0, 5, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2, 5, 6] [(0, 7), (1, 0), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [1, 0, 6, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2, 6] [(0, 7), (1, 0), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 0, 7, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2] [(0, 7), (1, 0), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 0, 8, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2, 8] [(0, 7), (1, 0), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 0), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 0), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [5, 7, 11, 4, 1, 6, 2, 8, 3, 4, 4, 0] [0, 5, 6, 2, 11] [7, 8, 3, 4, 1] [(0, 7), (1, 0), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 0, 3, 4, 2, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4] [(0, 7), (1, 0), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 0, 3, 4, 3, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4] [(0, 7), (1, 0), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 0, 3, 4, 5, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 5, 6] [(0, 7), (1, 0), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 0, 3, 4, 6, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 6] [(0, 7), (1, 0), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 0, 3, 4, 7, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4] [(0, 7), (1, 0), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 0, 3, 4, 8, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 8] [(0, 7), (1, 0), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 0, 3, 4, 9, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 9] [(0, 7), (1, 0), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 0, 3, 4, 10, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 10] [(0, 7), (1, 0), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 8
    exact leaf M hN [8, 2, 4, 9, 11, 1, 1, 2, 3, 10, 0, 1] [0, 8, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 8), (1, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 9
    exact leaf M hN [9, 2, 3, 4, 11, 1, 1, 2, 2, 10, 0, 1] [0, 9, 10] [7, 2, 3, 4, 11, 1] [(0, 9), (1, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 10
    exact leaf M hN [10, 2, 3, 4, 11, 1, 1, 2, 2, 4, 0, 1] [0, 10] [7, 2, 3, 4, 11, 1] [(0, 10), (1, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 11
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 0), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      exact leaf M hN [11, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 0] [0, 11] [7, 2, 1] [(0, 11), (1, 0), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [1, 0, 5, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2, 5, 6] [(0, 11), (1, 0), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [1, 0, 6, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2, 6] [(0, 11), (1, 0), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 0, 7, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2] [(0, 11), (1, 0), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 0, 8, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1] [7, 2, 8] [(0, 11), (1, 0), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 0), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 0), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [11, 2, 3, 4, 1, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 1] [(0, 11), (1, 0), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 0, 3, 4, 2, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4] [(0, 11), (1, 0), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 0, 3, 4, 3, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4] [(0, 11), (1, 0), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 0, 3, 4, 5, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 5, 6] [(0, 11), (1, 0), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 0, 3, 4, 6, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 6] [(0, 11), (1, 0), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 0, 3, 4, 7, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4] [(0, 11), (1, 0), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 0, 3, 4, 8, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 8] [(0, 11), (1, 0), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 0, 3, 4, 9, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 9] [(0, 11), (1, 0), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 0, 3, 4, 10, 6, 2, 2, 2, 4, 4, 0] [0, 1] [7, 2, 3, 4, 10] [(0, 11), (1, 0), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)

set_option maxHeartbeats 0 in
theorem br_3 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 12 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hw1 : 3 ∈ M.getD 1 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hN : ∀ v : ℕ, v < 12 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have ex := extra M hM
  obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ex 0 (by norm_num)
  interval_cases w0
  all_goals try (first | exact (hn0 rfl).elim | exact (hN0 (by decide)).elim)
  · -- w0 = 2
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [2, 7, 0, 4, 11, 1, 1, 8, 3, 4, 4, 1] [0, 2] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 3), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ex 11 (by norm_num)
      interval_cases w11
      all_goals try (first | exact (hn11 rfl).elim | exact (hN11 (by decide)).elim)
      · -- w11 = 2
        exact leaf M hN [1, 3, 4, 9, 11, 6, 2, 2, 2, 10, 0, 2] [0, 1, 3, 9, 10] [7, 2, 4, 11] [(0, 2), (1, 3), (2, 1), (11, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 3
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 3] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 2), (1, 3), (2, 1), (11, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 4
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 4] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 2), (1, 3), (2, 1), (11, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 5
        exact leaf M hN [1, 3, 4, 9, 11, 6, 2, 2, 2, 10, 0, 5] [0, 1, 3, 9, 10] [7, 2, 4, 11, 5, 6] [(0, 2), (1, 3), (2, 1), (11, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 6
        exact leaf M hN [1, 3, 4, 9, 11, 6, 2, 2, 2, 10, 0, 6] [0, 1, 3, 9, 10] [7, 2, 4, 11, 6] [(0, 2), (1, 3), (2, 1), (11, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 7
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 7] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 2), (1, 3), (2, 1), (11, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 8
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 8] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 2), (1, 3), (2, 1), (11, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 9
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 9] [0, 1, 2] [7, 8, 3, 4, 11, 9] [(0, 2), (1, 3), (2, 1), (11, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 10
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 10] [0, 1, 2] [7, 8, 3, 4, 11, 10] [(0, 2), (1, 3), (2, 1), (11, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [1, 3, 5, 4, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 3, 4] [7, 2, 5, 6] [(0, 2), (1, 3), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [1, 3, 6, 4, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 3, 4] [7, 2, 6] [(0, 2), (1, 3), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 3, 7, 4, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 3, 4] [7, 2] [(0, 2), (1, 3), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 3, 8, 4, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 3, 4] [7, 2, 8] [(0, 2), (1, 3), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [2, 7, 9, 4, 11, 1, 1, 8, 3, 10, 0, 1] [0, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 3), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [2, 7, 10, 4, 11, 1, 1, 8, 3, 4, 0, 1] [0, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 3), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [2, 7, 11, 4, 1, 1, 1, 8, 3, 4, 4, 0] [0, 2, 11] [7, 8, 3, 4, 1] [(0, 2), (1, 3), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 3, 4, 9, 2, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4] [(0, 2), (1, 3), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [2, 7, 11, 4, 3, 1, 1, 8, 3, 4, 4, 0] [0, 2, 11] [7, 8, 3, 4] [(0, 2), (1, 3), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 3, 4, 9, 5, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4, 5, 6] [(0, 2), (1, 3), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 3, 4, 9, 6, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4, 6] [(0, 2), (1, 3), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 3, 4, 9, 7, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4] [(0, 2), (1, 3), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 3, 4, 9, 8, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4, 8] [(0, 2), (1, 3), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [2, 7, 11, 4, 9, 1, 1, 8, 3, 4, 4, 0] [0, 2, 11] [7, 8, 3, 4, 9] [(0, 2), (1, 3), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [2, 7, 11, 4, 10, 1, 1, 8, 3, 4, 4, 0] [0, 2, 11] [7, 8, 3, 4, 10] [(0, 2), (1, 3), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 3
    exact leaf M hN [3, 2, 4, 9, 11, 1, 1, 2, 2, 10, 0, 1] [0, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 3), (1, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 4
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 3), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      exact leaf M hN [4, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 1] [(0, 4), (1, 3), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [4, 2, 5, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 5, 1] [(0, 4), (1, 3), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [4, 2, 6, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 6, 1] [(0, 4), (1, 3), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [4, 2, 7, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2] [(0, 4), (1, 3), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [4, 2, 8, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 8] [(0, 4), (1, 3), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 3), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 3), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      exact leaf M hN [4, 2, 11, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 11, 1] [(0, 4), (1, 3), (2, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 6
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [6, 7, 0, 4, 11, 1, 2, 8, 3, 4, 4, 1] [0, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 3), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ex 11 (by norm_num)
      interval_cases w11
      all_goals try (first | exact (hn11 rfl).elim | exact (hN11 (by decide)).elim)
      · -- w11 = 2
        exact leaf M hN [1, 3, 4, 9, 11, 6, 2, 2, 2, 10, 0, 2] [0, 1, 3, 9, 10] [7, 2, 4, 11] [(0, 6), (1, 3), (2, 1), (11, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 3
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 3] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 6), (1, 3), (2, 1), (11, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 4
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 4] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 6), (1, 3), (2, 1), (11, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 5
        exact leaf M hN [1, 3, 4, 9, 11, 6, 2, 2, 2, 10, 0, 5] [0, 1, 3, 9, 10] [7, 2, 4, 11, 5, 6] [(0, 6), (1, 3), (2, 1), (11, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 6
        exact leaf M hN [1, 3, 4, 9, 11, 6, 2, 2, 2, 10, 0, 6] [0, 1, 3, 9, 10] [7, 2, 4, 11, 6] [(0, 6), (1, 3), (2, 1), (11, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 7
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 7] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 6), (1, 3), (2, 1), (11, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 8
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 8] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 6), (1, 3), (2, 1), (11, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 9
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 9] [0, 1, 2] [7, 8, 3, 4, 11, 9] [(0, 6), (1, 3), (2, 1), (11, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 10
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 10] [0, 1, 2] [7, 8, 3, 4, 11, 10] [(0, 6), (1, 3), (2, 1), (11, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [1, 3, 5, 4, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 3, 4] [7, 2, 5, 6] [(0, 6), (1, 3), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [1, 3, 6, 4, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 3, 4] [7, 2, 6] [(0, 6), (1, 3), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 3, 7, 4, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 3, 4] [7, 2] [(0, 6), (1, 3), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 3, 8, 4, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 3, 4] [7, 2, 8] [(0, 6), (1, 3), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [6, 7, 9, 4, 11, 1, 2, 8, 3, 10, 0, 1] [0, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 3), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [6, 7, 10, 4, 11, 1, 2, 8, 3, 4, 0, 1] [0, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 3), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [6, 7, 11, 4, 1, 1, 2, 8, 3, 4, 4, 0] [0, 6, 2, 11] [7, 8, 3, 4, 1] [(0, 6), (1, 3), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 3, 4, 9, 2, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4] [(0, 6), (1, 3), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 2, 11, 4, 3, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4] [(0, 6), (1, 3), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 3, 4, 9, 5, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4, 5, 6] [(0, 6), (1, 3), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 3, 4, 9, 6, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4, 6] [(0, 6), (1, 3), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 3, 4, 9, 7, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4] [(0, 6), (1, 3), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 3, 4, 9, 8, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4, 8] [(0, 6), (1, 3), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 2, 11, 4, 9, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4, 9] [(0, 6), (1, 3), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 2, 11, 4, 10, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4, 10] [(0, 6), (1, 3), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 7
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 3), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ex 11 (by norm_num)
      interval_cases w11
      all_goals try (first | exact (hn11 rfl).elim | exact (hN11 (by decide)).elim)
      · -- w11 = 2
        exact leaf M hN [1, 3, 4, 9, 11, 6, 2, 2, 2, 10, 0, 2] [0, 1, 3, 9, 10] [7, 2, 4, 11] [(0, 7), (1, 3), (2, 1), (11, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 3
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 3] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 7), (1, 3), (2, 1), (11, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 4
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 4] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 7), (1, 3), (2, 1), (11, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 5
        exact leaf M hN [1, 3, 4, 9, 11, 6, 2, 2, 2, 10, 0, 5] [0, 1, 3, 9, 10] [7, 2, 4, 11, 5, 6] [(0, 7), (1, 3), (2, 1), (11, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 6
        exact leaf M hN [1, 3, 4, 9, 11, 6, 2, 2, 2, 10, 0, 6] [0, 1, 3, 9, 10] [7, 2, 4, 11, 6] [(0, 7), (1, 3), (2, 1), (11, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 7
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 7] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 7), (1, 3), (2, 1), (11, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 8
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 8] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 7), (1, 3), (2, 1), (11, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 9
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 9] [0, 1, 2] [7, 8, 3, 4, 11, 9] [(0, 7), (1, 3), (2, 1), (11, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 10
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 10] [0, 1, 2] [7, 8, 3, 4, 11, 10] [(0, 7), (1, 3), (2, 1), (11, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [1, 3, 5, 4, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 3, 4] [7, 2, 5, 6] [(0, 7), (1, 3), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [1, 3, 6, 4, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 3, 4] [7, 2, 6] [(0, 7), (1, 3), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 3, 7, 4, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 3, 4] [7, 2] [(0, 7), (1, 3), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 3, 8, 4, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 3, 4] [7, 2, 8] [(0, 7), (1, 3), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 3), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 3), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [5, 7, 11, 4, 1, 6, 2, 8, 3, 4, 4, 0] [0, 5, 6, 2, 11] [7, 8, 3, 4, 1] [(0, 7), (1, 3), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 3, 4, 9, 2, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4] [(0, 7), (1, 3), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 2, 11, 4, 3, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4] [(0, 7), (1, 3), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 3, 4, 9, 5, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4, 5, 6] [(0, 7), (1, 3), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 3, 4, 9, 6, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4, 6] [(0, 7), (1, 3), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 3, 4, 9, 7, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4] [(0, 7), (1, 3), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 3, 4, 9, 8, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4, 8] [(0, 7), (1, 3), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 2, 11, 4, 9, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4, 9] [(0, 7), (1, 3), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 2, 11, 4, 10, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4, 10] [(0, 7), (1, 3), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 8
    exact leaf M hN [8, 2, 4, 9, 11, 1, 1, 2, 3, 10, 0, 1] [0, 8, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 8), (1, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 9
    exact leaf M hN [9, 2, 3, 4, 11, 1, 1, 2, 2, 10, 0, 1] [0, 9, 10] [7, 2, 3, 4, 11, 1] [(0, 9), (1, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 10
    exact leaf M hN [10, 2, 3, 4, 11, 1, 1, 2, 2, 4, 0, 1] [0, 10] [7, 2, 3, 4, 11, 1] [(0, 10), (1, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 11
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 3), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      exact leaf M hN [11, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 0] [0, 11] [7, 2, 1] [(0, 11), (1, 3), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [1, 3, 5, 4, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 3, 4] [7, 2, 5, 6] [(0, 11), (1, 3), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [1, 3, 6, 4, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 3, 4] [7, 2, 6] [(0, 11), (1, 3), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 3, 7, 4, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 3, 4] [7, 2] [(0, 11), (1, 3), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 3, 8, 4, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 3, 4] [7, 2, 8] [(0, 11), (1, 3), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 3), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 3), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [11, 2, 3, 4, 1, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 1] [(0, 11), (1, 3), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 3, 4, 9, 2, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4] [(0, 11), (1, 3), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [11, 2, 3, 4, 3, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4] [(0, 11), (1, 3), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 3, 4, 9, 5, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4, 5, 6] [(0, 11), (1, 3), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 3, 4, 9, 6, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4, 6] [(0, 11), (1, 3), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 3, 4, 9, 7, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4] [(0, 11), (1, 3), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 3, 4, 9, 8, 6, 2, 2, 2, 10, 0, 0] [0, 1, 3, 9, 10] [7, 2, 4, 8] [(0, 11), (1, 3), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [11, 2, 3, 4, 9, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 9] [(0, 11), (1, 3), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [11, 2, 3, 4, 10, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 10] [(0, 11), (1, 3), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)

set_option maxHeartbeats 0 in
theorem br_4 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 12 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hw1 : 4 ∈ M.getD 1 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hN : ∀ v : ℕ, v < 12 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have ex := extra M hM
  obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ex 0 (by norm_num)
  interval_cases w0
  all_goals try (first | exact (hn0 rfl).elim | exact (hN0 (by decide)).elim)
  · -- w0 = 2
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [2, 7, 0, 4, 11, 1, 1, 8, 3, 4, 4, 1] [0, 2] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 4), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 1, 1] [0, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 2), (1, 4), (2, 1), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 2, 0] [0, 1, 4] [7, 2, 3, 9, 10] [(0, 2), (1, 4), (2, 1), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 3, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 2), (1, 4), (2, 1), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 5, 0] [0, 1, 4] [7, 2, 3, 9, 10, 5, 6] [(0, 2), (1, 4), (2, 1), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 6, 0] [0, 1, 4] [7, 2, 3, 9, 10, 6] [(0, 2), (1, 4), (2, 1), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 7, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 2), (1, 4), (2, 1), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 8, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 2), (1, 4), (2, 1), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 9, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 2), (1, 4), (2, 1), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 11, 1] [0, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 2), (1, 4), (2, 1), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [1, 4, 5, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 4] [7, 2, 5, 6] [(0, 2), (1, 4), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [1, 4, 6, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 4] [7, 2, 6] [(0, 2), (1, 4), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 4, 7, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 4] [7, 2] [(0, 2), (1, 4), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 4, 8, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 4] [7, 2, 8] [(0, 2), (1, 4), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [2, 7, 9, 4, 11, 1, 1, 8, 3, 10, 0, 1] [0, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 4), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [2, 7, 10, 4, 11, 1, 1, 8, 3, 4, 0, 1] [0, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 4), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 1, 1] [0, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 2), (1, 4), (2, 11), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 2, 0] [0, 1, 4] [7, 2, 3, 9, 10] [(0, 2), (1, 4), (2, 11), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 3, 0] [0, 1, 4] [7, 2, 3, 9, 10] [(0, 2), (1, 4), (2, 11), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 5, 0] [0, 1, 4] [7, 2, 3, 9, 10, 5, 6] [(0, 2), (1, 4), (2, 11), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 6, 0] [0, 1, 4] [7, 2, 3, 9, 10, 6] [(0, 2), (1, 4), (2, 11), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 7, 0] [0, 1, 4] [7, 2, 3, 9, 10] [(0, 2), (1, 4), (2, 11), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 8, 0] [0, 1, 4] [7, 2, 3, 9, 10, 8] [(0, 2), (1, 4), (2, 11), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 9, 0] [0, 1, 4] [7, 2, 3, 9, 10] [(0, 2), (1, 4), (2, 11), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 11, 1] [0, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 2), (1, 4), (2, 11), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 3
    exact leaf M hN [3, 2, 4, 9, 11, 1, 1, 2, 2, 10, 0, 1] [0, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 3), (1, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 4
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 4), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      exact leaf M hN [4, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 1] [(0, 4), (1, 4), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [4, 2, 5, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 5, 1] [(0, 4), (1, 4), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [4, 2, 6, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 6, 1] [(0, 4), (1, 4), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [4, 2, 7, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2] [(0, 4), (1, 4), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [4, 2, 8, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 8] [(0, 4), (1, 4), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 4), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 4), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      exact leaf M hN [4, 2, 11, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 11, 1] [(0, 4), (1, 4), (2, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 6
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [6, 7, 0, 4, 11, 1, 2, 8, 3, 4, 4, 1] [0, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 4), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [6, 7, 4, 9, 0, 1, 2, 8, 3, 10, 1, 1] [0, 6, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 6), (1, 4), (2, 1), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 2, 0] [0, 1, 4] [7, 2, 3, 9, 10] [(0, 6), (1, 4), (2, 1), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 3, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 6), (1, 4), (2, 1), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 5, 0] [0, 1, 4] [7, 2, 3, 9, 10, 5, 6] [(0, 6), (1, 4), (2, 1), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 6, 0] [0, 1, 4] [7, 2, 3, 9, 10, 6] [(0, 6), (1, 4), (2, 1), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 7, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 6), (1, 4), (2, 1), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 8, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 6), (1, 4), (2, 1), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 9, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 6), (1, 4), (2, 1), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [6, 7, 4, 9, 0, 1, 2, 8, 3, 10, 11, 1] [0, 6, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 6), (1, 4), (2, 1), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [1, 4, 5, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 4] [7, 2, 5, 6] [(0, 6), (1, 4), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [1, 4, 6, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 4] [7, 2, 6] [(0, 6), (1, 4), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 4, 7, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 4] [7, 2] [(0, 6), (1, 4), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 4, 8, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 4] [7, 2, 8] [(0, 6), (1, 4), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [6, 7, 9, 4, 11, 1, 2, 8, 3, 10, 0, 1] [0, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 4), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [6, 7, 10, 4, 11, 1, 2, 8, 3, 4, 0, 1] [0, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 4), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [6, 7, 4, 9, 0, 1, 2, 8, 3, 10, 1, 1] [0, 6, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 6), (1, 4), (2, 11), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 2, 0] [0, 1, 4] [7, 2, 3, 9, 10] [(0, 6), (1, 4), (2, 11), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 3, 0] [0, 1, 4] [7, 2, 3, 9, 10] [(0, 6), (1, 4), (2, 11), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 5, 0] [0, 1, 4] [7, 2, 3, 9, 10, 5, 6] [(0, 6), (1, 4), (2, 11), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 6, 0] [0, 1, 4] [7, 2, 3, 9, 10, 6] [(0, 6), (1, 4), (2, 11), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 7, 0] [0, 1, 4] [7, 2, 3, 9, 10] [(0, 6), (1, 4), (2, 11), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 8, 0] [0, 1, 4] [7, 2, 3, 9, 10, 8] [(0, 6), (1, 4), (2, 11), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 9, 0] [0, 1, 4] [7, 2, 3, 9, 10] [(0, 6), (1, 4), (2, 11), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [6, 7, 4, 9, 0, 1, 2, 8, 3, 10, 11, 1] [0, 6, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 6), (1, 4), (2, 11), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 7
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 4), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 1, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 7), (1, 4), (2, 1), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 2, 0] [0, 1, 4] [7, 2, 3, 9, 10] [(0, 7), (1, 4), (2, 1), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 3, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 7), (1, 4), (2, 1), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 5, 0] [0, 1, 4] [7, 2, 3, 9, 10, 5, 6] [(0, 7), (1, 4), (2, 1), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 6, 0] [0, 1, 4] [7, 2, 3, 9, 10, 6] [(0, 7), (1, 4), (2, 1), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 7, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 7), (1, 4), (2, 1), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 8, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 7), (1, 4), (2, 1), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 9, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 7), (1, 4), (2, 1), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 11, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 7), (1, 4), (2, 1), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [1, 4, 5, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 4] [7, 2, 5, 6] [(0, 7), (1, 4), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [1, 4, 6, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 4] [7, 2, 6] [(0, 7), (1, 4), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 4, 7, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 4] [7, 2] [(0, 7), (1, 4), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 4, 8, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 4] [7, 2, 8] [(0, 7), (1, 4), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 4), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 4), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 1, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 7), (1, 4), (2, 11), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 2, 0] [0, 1, 4] [7, 2, 3, 9, 10] [(0, 7), (1, 4), (2, 11), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 3, 0] [0, 1, 4] [7, 2, 3, 9, 10] [(0, 7), (1, 4), (2, 11), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 5, 0] [0, 1, 4] [7, 2, 3, 9, 10, 5, 6] [(0, 7), (1, 4), (2, 11), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 6, 0] [0, 1, 4] [7, 2, 3, 9, 10, 6] [(0, 7), (1, 4), (2, 11), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 7, 0] [0, 1, 4] [7, 2, 3, 9, 10] [(0, 7), (1, 4), (2, 11), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 8, 0] [0, 1, 4] [7, 2, 3, 9, 10, 8] [(0, 7), (1, 4), (2, 11), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 4, 3, 9, 0, 6, 2, 2, 2, 10, 9, 0] [0, 1, 4] [7, 2, 3, 9, 10] [(0, 7), (1, 4), (2, 11), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 11, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 7), (1, 4), (2, 11), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 8
    exact leaf M hN [8, 2, 4, 9, 11, 1, 1, 2, 3, 10, 0, 1] [0, 8, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 8), (1, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 9
    exact leaf M hN [9, 2, 3, 4, 11, 1, 1, 2, 2, 10, 0, 1] [0, 9, 10] [7, 2, 3, 4, 11, 1] [(0, 9), (1, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 10
    exact leaf M hN [10, 2, 3, 4, 11, 1, 1, 2, 2, 4, 0, 1] [0, 10] [7, 2, 3, 4, 11, 1] [(0, 10), (1, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 11
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 4), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      exact leaf M hN [11, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 0] [0, 11] [7, 2, 1] [(0, 11), (1, 4), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [1, 4, 5, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 4] [7, 2, 5, 6] [(0, 11), (1, 4), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [1, 4, 6, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 4] [7, 2, 6] [(0, 11), (1, 4), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 4, 7, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 4] [7, 2] [(0, 11), (1, 4), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 4, 8, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 4] [7, 2, 8] [(0, 11), (1, 4), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 4), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 4), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [11, 2, 3, 4, 1, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 1] [(0, 11), (1, 4), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [11, 2, 3, 4, 2, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4] [(0, 11), (1, 4), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [11, 2, 3, 4, 3, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4] [(0, 11), (1, 4), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [11, 2, 3, 4, 5, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 5, 1] [(0, 11), (1, 4), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [11, 2, 3, 4, 6, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 6, 1] [(0, 11), (1, 4), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [11, 2, 3, 4, 7, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4] [(0, 11), (1, 4), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [11, 2, 3, 4, 8, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 8] [(0, 11), (1, 4), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [11, 2, 3, 4, 9, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 9] [(0, 11), (1, 4), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [11, 2, 3, 4, 10, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 10] [(0, 11), (1, 4), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)

set_option maxHeartbeats 0 in
theorem br_5 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 12 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hw1 : 5 ∈ M.getD 1 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hN : ∀ v : ℕ, v < 12 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have ex := extra M hM
  obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ex 6 (by norm_num)
  interval_cases w6
  all_goals try (first | exact (hn6 rfl).elim | exact (hN6 (by decide)).elim)
  · -- w6 = 0
    exact leaf M hN [5, 2, 3, 4, 11, 6, 0, 2, 2, 4, 4, 1] [0, 5, 6] [7, 2, 3, 4, 11, 1] [(1, 5), (6, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w6 = 3
    exact leaf M hN [5, 2, 4, 9, 11, 6, 3, 2, 2, 10, 0, 1] [0, 5, 6, 3, 9, 10] [7, 2, 4, 11, 1] [(1, 5), (6, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w6 = 4
    obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ex 0 (by norm_num)
    interval_cases w0
    all_goals try (first | exact (hn0 rfl).elim | exact (hN0 (by decide)).elim)
    · -- w0 = 2
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
      interval_cases w2
      all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
      · -- w2 = 0
        exact leaf M hN [2, 7, 0, 4, 11, 1, 1, 8, 3, 4, 4, 1] [0, 2] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 5), (2, 0), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 1
        exact leaf M hN [5, 2, 1, 0, 0, 6, 4, 2, 2, 0, 0, 1] [0, 5, 6, 4] [7, 2, 1] [(0, 2), (1, 5), (2, 1), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 5
        exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 5), (2, 5), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 6
        exact leaf M hN [1, 5, 6, 0, 0, 1, 2, 2, 2, 0, 0, 0] [0, 1, 5] [7, 2, 6] [(0, 2), (1, 5), (2, 6), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 7
        exact leaf M hN [1, 5, 7, 0, 0, 1, 2, 2, 2, 0, 0, 0] [0, 1, 5] [7, 2] [(0, 2), (1, 5), (2, 7), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 8
        exact leaf M hN [1, 5, 8, 0, 0, 1, 2, 2, 2, 0, 0, 0] [0, 1, 5] [7, 2, 8] [(0, 2), (1, 5), (2, 8), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 9
        exact leaf M hN [2, 7, 9, 4, 11, 1, 1, 8, 3, 10, 0, 1] [0, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 5), (2, 9), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 10
        exact leaf M hN [2, 7, 10, 4, 11, 1, 1, 8, 3, 4, 0, 1] [0, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 5), (2, 10), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 11
        exact leaf M hN [5, 2, 11, 0, 0, 6, 4, 2, 2, 0, 0, 1] [0, 5, 6, 4] [7, 2, 11, 1] [(0, 2), (1, 5), (2, 11), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 3
      exact leaf M hN [3, 2, 4, 9, 11, 1, 1, 2, 2, 10, 0, 1] [0, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 3), (1, 5), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 4
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
      interval_cases w2
      all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
      · -- w2 = 0
        exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 5), (2, 0), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 1
        exact leaf M hN [4, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 1] [(0, 4), (1, 5), (2, 1), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 5
        exact leaf M hN [4, 2, 5, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 5, 1] [(0, 4), (1, 5), (2, 5), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 6
        exact leaf M hN [4, 2, 6, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 6, 1] [(0, 4), (1, 5), (2, 6), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 7
        exact leaf M hN [4, 2, 7, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2] [(0, 4), (1, 5), (2, 7), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 8
        exact leaf M hN [4, 2, 8, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 8] [(0, 4), (1, 5), (2, 8), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 9
        exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 5), (2, 9), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 10
        exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 5), (2, 10), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 11
        exact leaf M hN [4, 2, 11, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 11, 1] [(0, 4), (1, 5), (2, 11), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 6
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
      interval_cases w2
      all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
      · -- w2 = 0
        exact leaf M hN [6, 7, 0, 4, 11, 1, 2, 8, 3, 4, 4, 1] [0, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 5), (2, 0), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 1
        exact leaf M hN [6, 2, 1, 0, 0, 1, 4, 2, 2, 0, 0, 1] [0, 6, 4] [7, 2, 1] [(0, 6), (1, 5), (2, 1), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 5
        exact leaf M hN [6, 2, 5, 0, 0, 1, 4, 2, 2, 0, 0, 1] [0, 6, 4] [7, 2, 5, 1] [(0, 6), (1, 5), (2, 5), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 6
        exact leaf M hN [1, 5, 6, 0, 0, 1, 2, 2, 2, 0, 0, 0] [0, 1, 5] [7, 2, 6] [(0, 6), (1, 5), (2, 6), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 7
        exact leaf M hN [1, 5, 7, 0, 0, 1, 2, 2, 2, 0, 0, 0] [0, 1, 5] [7, 2] [(0, 6), (1, 5), (2, 7), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 8
        exact leaf M hN [1, 5, 8, 0, 0, 1, 2, 2, 2, 0, 0, 0] [0, 1, 5] [7, 2, 8] [(0, 6), (1, 5), (2, 8), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 9
        exact leaf M hN [6, 7, 9, 4, 11, 1, 2, 8, 3, 10, 0, 1] [0, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 5), (2, 9), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 10
        exact leaf M hN [6, 7, 10, 4, 11, 1, 2, 8, 3, 4, 0, 1] [0, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 5), (2, 10), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 11
        exact leaf M hN [6, 2, 11, 0, 0, 1, 4, 2, 2, 0, 0, 1] [0, 6, 4] [7, 2, 11, 1] [(0, 6), (1, 5), (2, 11), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 7
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
      interval_cases w2
      all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
      · -- w2 = 0
        exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 5), (2, 0), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 1
        exact leaf M hN [5, 2, 1, 0, 0, 6, 4, 2, 2, 0, 0, 1] [0, 5, 6, 4] [7, 2, 1] [(0, 7), (1, 5), (2, 1), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 5
        exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 5), (2, 5), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 6
        exact leaf M hN [1, 5, 6, 0, 0, 1, 2, 2, 2, 0, 0, 0] [0, 1, 5] [7, 2, 6] [(0, 7), (1, 5), (2, 6), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 7
        exact leaf M hN [1, 5, 7, 0, 0, 1, 2, 2, 2, 0, 0, 0] [0, 1, 5] [7, 2] [(0, 7), (1, 5), (2, 7), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 8
        exact leaf M hN [1, 5, 8, 0, 0, 1, 2, 2, 2, 0, 0, 0] [0, 1, 5] [7, 2, 8] [(0, 7), (1, 5), (2, 8), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 9
        exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 5), (2, 9), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 10
        exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 5), (2, 10), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 11
        exact leaf M hN [5, 2, 11, 0, 0, 6, 4, 2, 2, 0, 0, 1] [0, 5, 6, 4] [7, 2, 11, 1] [(0, 7), (1, 5), (2, 11), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 8
      exact leaf M hN [8, 2, 4, 9, 11, 1, 1, 2, 3, 10, 0, 1] [0, 8, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 8), (1, 5), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 9
      exact leaf M hN [9, 2, 3, 4, 11, 1, 1, 2, 2, 10, 0, 1] [0, 9, 10] [7, 2, 3, 4, 11, 1] [(0, 9), (1, 5), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 10
      exact leaf M hN [10, 2, 3, 4, 11, 1, 1, 2, 2, 4, 0, 1] [0, 10] [7, 2, 3, 4, 11, 1] [(0, 10), (1, 5), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 11
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
      interval_cases w2
      all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
      · -- w2 = 0
        exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 5), (2, 0), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 1
        exact leaf M hN [5, 2, 1, 0, 0, 6, 4, 2, 2, 0, 0, 1] [0, 5, 6, 4] [7, 2, 1] [(0, 11), (1, 5), (2, 1), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 5
        exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 5), (2, 5), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 6
        exact leaf M hN [1, 5, 6, 0, 0, 1, 2, 2, 2, 0, 0, 0] [0, 1, 5] [7, 2, 6] [(0, 11), (1, 5), (2, 6), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 7
        exact leaf M hN [1, 5, 7, 0, 0, 1, 2, 2, 2, 0, 0, 0] [0, 1, 5] [7, 2] [(0, 11), (1, 5), (2, 7), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 8
        exact leaf M hN [1, 5, 8, 0, 0, 1, 2, 2, 2, 0, 0, 0] [0, 1, 5] [7, 2, 8] [(0, 11), (1, 5), (2, 8), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 9
        exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 5), (2, 9), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 10
        exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 5), (2, 10), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 11
        exact leaf M hN [5, 2, 11, 0, 0, 6, 4, 2, 2, 0, 0, 1] [0, 5, 6, 4] [7, 2, 11, 1] [(0, 11), (1, 5), (2, 11), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w6 = 5
    exact leaf M hN [5, 2, 3, 4, 11, 6, 5, 2, 2, 4, 4, 1] [0, 5, 6] [7, 2, 3, 4, 11, 1] [(1, 5), (6, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w6 = 7
    obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ex 0 (by norm_num)
    interval_cases w0
    all_goals try (first | exact (hn0 rfl).elim | exact (hN0 (by decide)).elim)
    · -- w0 = 2
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 1, 1] [0, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 2), (1, 5), (6, 7), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 5, 3, 9, 0, 1, 2, 2, 2, 10, 2, 0] [0, 1, 5] [7, 2, 3, 9, 10] [(0, 2), (1, 5), (6, 7), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 3, 1] [0, 2, 4] [7, 8, 3, 9, 10] [(0, 2), (1, 5), (6, 7), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 5, 1] [0, 2, 4] [7, 8, 3, 9, 10, 5, 1] [(0, 2), (1, 5), (6, 7), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 6, 1] [0, 2, 4] [7, 8, 3, 9, 10, 6, 1] [(0, 2), (1, 5), (6, 7), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 7, 1] [0, 2, 4] [7, 8, 3, 9, 10] [(0, 2), (1, 5), (6, 7), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 8, 1] [0, 2, 4] [7, 8, 3, 9, 10] [(0, 2), (1, 5), (6, 7), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 9, 1] [0, 2, 4] [7, 8, 3, 9, 10] [(0, 2), (1, 5), (6, 7), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 11, 1] [0, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 2), (1, 5), (6, 7), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 3
      exact leaf M hN [3, 2, 4, 9, 11, 1, 1, 2, 2, 10, 0, 1] [0, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 3), (1, 5), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 4
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
      interval_cases w2
      all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
      · -- w2 = 0
        exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 5), (2, 0), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 1
        exact leaf M hN [4, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 1] [(0, 4), (1, 5), (2, 1), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 5
        exact leaf M hN [4, 2, 5, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 5, 1] [(0, 4), (1, 5), (2, 5), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 6
        exact leaf M hN [4, 2, 6, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 6, 1] [(0, 4), (1, 5), (2, 6), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 7
        exact leaf M hN [4, 2, 7, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2] [(0, 4), (1, 5), (2, 7), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 8
        exact leaf M hN [4, 2, 8, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 8] [(0, 4), (1, 5), (2, 8), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 9
        exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 5), (2, 9), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 10
        exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 5), (2, 10), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 11
        exact leaf M hN [4, 2, 11, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 11, 1] [(0, 4), (1, 5), (2, 11), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 6
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [6, 7, 4, 9, 0, 1, 2, 8, 3, 10, 1, 1] [0, 6, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 6), (1, 5), (6, 7), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 5, 3, 9, 0, 1, 2, 2, 2, 10, 2, 0] [0, 1, 5] [7, 2, 3, 9, 10] [(0, 6), (1, 5), (6, 7), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 3, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(0, 6), (1, 5), (6, 7), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 5, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6] [(0, 6), (1, 5), (6, 7), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 6, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10, 6] [(0, 6), (1, 5), (6, 7), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 7, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(0, 6), (1, 5), (6, 7), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 8, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(0, 6), (1, 5), (6, 7), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 9, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(0, 6), (1, 5), (6, 7), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [6, 7, 4, 9, 0, 1, 2, 8, 3, 10, 11, 1] [0, 6, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 6), (1, 5), (6, 7), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 7
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 1, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 7), (1, 5), (6, 7), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 5, 3, 9, 0, 1, 2, 2, 2, 10, 2, 0] [0, 1, 5] [7, 2, 3, 9, 10] [(0, 7), (1, 5), (6, 7), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 3, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(0, 7), (1, 5), (6, 7), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 5, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6] [(0, 7), (1, 5), (6, 7), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 6, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10, 6] [(0, 7), (1, 5), (6, 7), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 7, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(0, 7), (1, 5), (6, 7), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 8, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(0, 7), (1, 5), (6, 7), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 9, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(0, 7), (1, 5), (6, 7), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 11, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 7), (1, 5), (6, 7), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 8
      exact leaf M hN [8, 2, 4, 9, 11, 1, 1, 2, 3, 10, 0, 1] [0, 8, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 8), (1, 5), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 9
      exact leaf M hN [9, 2, 3, 4, 11, 1, 1, 2, 2, 10, 0, 1] [0, 9, 10] [7, 2, 3, 4, 11, 1] [(0, 9), (1, 5), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 10
      exact leaf M hN [10, 2, 3, 4, 11, 1, 1, 2, 2, 4, 0, 1] [0, 10] [7, 2, 3, 4, 11, 1] [(0, 10), (1, 5), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [11, 2, 3, 4, 1, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 1] [(0, 11), (1, 5), (4, 1), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 5, 3, 4, 2, 1, 2, 2, 2, 4, 4, 0] [0, 1, 5] [7, 2, 3, 4] [(0, 11), (1, 5), (4, 2), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 5, 3, 4, 3, 1, 2, 2, 2, 4, 4, 0] [0, 1, 5] [7, 2, 3, 4] [(0, 11), (1, 5), (4, 3), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [11, 2, 3, 4, 5, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 5, 1] [(0, 11), (1, 5), (4, 5), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 5, 3, 4, 6, 1, 2, 2, 2, 4, 4, 0] [0, 1, 5] [7, 2, 3, 4, 6] [(0, 11), (1, 5), (4, 6), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 5, 3, 4, 7, 1, 2, 2, 2, 4, 4, 0] [0, 1, 5] [7, 2, 3, 4] [(0, 11), (1, 5), (4, 7), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 5, 3, 4, 8, 1, 2, 2, 2, 4, 4, 0] [0, 1, 5] [7, 2, 3, 4, 8] [(0, 11), (1, 5), (4, 8), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 5, 3, 4, 9, 1, 2, 2, 2, 4, 4, 0] [0, 1, 5] [7, 2, 3, 4, 9] [(0, 11), (1, 5), (4, 9), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 5, 3, 4, 10, 1, 2, 2, 2, 4, 4, 0] [0, 1, 5] [7, 2, 3, 4, 10] [(0, 11), (1, 5), (4, 10), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w6 = 8
    exact leaf M hN [5, 2, 4, 9, 11, 6, 8, 2, 3, 10, 0, 1] [0, 5, 6, 8, 3, 9, 10] [7, 2, 4, 11, 1] [(1, 5), (6, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w6 = 9
    exact leaf M hN [5, 2, 3, 4, 11, 6, 9, 2, 2, 10, 0, 1] [0, 5, 6, 9, 10] [7, 2, 3, 4, 11, 1] [(1, 5), (6, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w6 = 10
    exact leaf M hN [5, 2, 3, 4, 11, 6, 10, 2, 2, 4, 0, 1] [0, 5, 6, 10] [7, 2, 3, 4, 11, 1] [(1, 5), (6, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w6 = 11
    obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
    interval_cases w10
    all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
    · -- w10 = 1
      exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 1, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 1] [(1, 5), (6, 11), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w10 = 2
      exact leaf M hN [1, 5, 3, 9, 0, 1, 2, 2, 2, 10, 2, 0] [0, 1, 5] [7, 2, 3, 9, 10] [(1, 5), (6, 11), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w10 = 3
      exact leaf M hN [1, 2, 4, 9, 0, 0, 0, 8, 3, 10, 3, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(1, 5), (6, 11), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w10 = 5
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ex 11 (by norm_num)
      interval_cases w11
      all_goals try (first | exact (hn11 rfl).elim | exact (hN11 (by decide)).elim)
      · -- w11 = 2
        exact leaf M hN [1, 5, 3, 4, 11, 1, 2, 2, 2, 4, 4, 2] [0, 1, 5] [7, 2, 3, 4, 11] [(1, 5), (6, 11), (10, 5), (11, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 3
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 5, 3] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6, 11] [(1, 5), (6, 11), (10, 5), (11, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 4
        exact leaf M hN [1, 5, 3, 4, 11, 1, 2, 2, 2, 4, 4, 4] [0, 1, 5] [7, 2, 3, 4, 11] [(1, 5), (6, 11), (10, 5), (11, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 5
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 5, 5] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6, 11] [(1, 5), (6, 11), (10, 5), (11, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 6
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 5, 6] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6, 11] [(1, 5), (6, 11), (10, 5), (11, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 7
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 5, 7] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6, 11] [(1, 5), (6, 11), (10, 5), (11, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 8
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 5, 8] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6, 11] [(1, 5), (6, 11), (10, 5), (11, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 9
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 5, 9] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6, 11] [(1, 5), (6, 11), (10, 5), (11, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 10
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 5, 10] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6, 11] [(1, 5), (6, 11), (10, 5), (11, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w10 = 6
      exact leaf M hN [1, 5, 3, 9, 0, 1, 2, 2, 2, 10, 6, 0] [0, 1, 5] [7, 2, 3, 9, 10, 6] [(1, 5), (6, 11), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w10 = 7
      exact leaf M hN [1, 2, 4, 9, 0, 0, 0, 8, 3, 10, 7, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(1, 5), (6, 11), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w10 = 8
      exact leaf M hN [1, 2, 4, 9, 0, 0, 0, 8, 3, 10, 8, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(1, 5), (6, 11), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w10 = 9
      exact leaf M hN [1, 2, 4, 9, 0, 0, 0, 8, 3, 10, 9, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(1, 5), (6, 11), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w10 = 11
      exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 11, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(1, 5), (6, 11), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)

set_option maxHeartbeats 0 in
theorem br_6 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 12 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hw1 : 6 ∈ M.getD 1 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hN : ∀ v : ℕ, v < 12 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have ex := extra M hM
  obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ex 6 (by norm_num)
  interval_cases w6
  all_goals try (first | exact (hn6 rfl).elim | exact (hN6 (by decide)).elim)
  · -- w6 = 0
    exact leaf M hN [5, 2, 3, 4, 11, 6, 0, 2, 2, 4, 4, 1] [0, 5, 6] [7, 2, 3, 4, 11, 1] [(1, 6), (6, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w6 = 3
    exact leaf M hN [5, 2, 4, 9, 11, 6, 3, 2, 2, 10, 0, 1] [0, 5, 6, 3, 9, 10] [7, 2, 4, 11, 1] [(1, 6), (6, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w6 = 4
    obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ex 0 (by norm_num)
    interval_cases w0
    all_goals try (first | exact (hn0 rfl).elim | exact (hN0 (by decide)).elim)
    · -- w0 = 2
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
      interval_cases w2
      all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
      · -- w2 = 0
        exact leaf M hN [2, 7, 0, 4, 11, 1, 1, 8, 3, 4, 4, 1] [0, 2] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 6), (2, 0), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 1
        exact leaf M hN [5, 2, 1, 0, 0, 6, 4, 2, 2, 0, 0, 1] [0, 5, 6, 4] [7, 2, 1] [(0, 2), (1, 6), (2, 1), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 5
        exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 6), (2, 5), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 6
        exact leaf M hN [2, 7, 6, 4, 11, 1, 2, 8, 3, 4, 4, 1] [0, 2, 6] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 6), (2, 6), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 7
        exact leaf M hN [1, 6, 7, 0, 0, 0, 1, 2, 2, 0, 0, 0] [0, 1, 6] [7, 2] [(0, 2), (1, 6), (2, 7), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 8
        exact leaf M hN [1, 6, 8, 0, 0, 0, 1, 2, 2, 0, 0, 0] [0, 1, 6] [7, 2, 8] [(0, 2), (1, 6), (2, 8), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 9
        exact leaf M hN [2, 7, 9, 4, 11, 1, 1, 8, 3, 10, 0, 1] [0, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 6), (2, 9), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 10
        exact leaf M hN [2, 7, 10, 4, 11, 1, 1, 8, 3, 4, 0, 1] [0, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 6), (2, 10), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 11
        exact leaf M hN [5, 2, 11, 0, 0, 6, 4, 2, 2, 0, 0, 1] [0, 5, 6, 4] [7, 2, 11, 1] [(0, 2), (1, 6), (2, 11), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 3
      exact leaf M hN [3, 2, 4, 9, 11, 1, 1, 2, 2, 10, 0, 1] [0, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 3), (1, 6), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 4
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
      interval_cases w2
      all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
      · -- w2 = 0
        exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 6), (2, 0), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 1
        exact leaf M hN [4, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 1] [(0, 4), (1, 6), (2, 1), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 5
        exact leaf M hN [4, 2, 5, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 5, 1] [(0, 4), (1, 6), (2, 5), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 6
        exact leaf M hN [4, 2, 6, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 6, 1] [(0, 4), (1, 6), (2, 6), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 7
        exact leaf M hN [4, 2, 7, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2] [(0, 4), (1, 6), (2, 7), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 8
        exact leaf M hN [4, 2, 8, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 8] [(0, 4), (1, 6), (2, 8), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 9
        exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 6), (2, 9), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 10
        exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 6), (2, 10), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 11
        exact leaf M hN [4, 2, 11, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 11, 1] [(0, 4), (1, 6), (2, 11), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 6
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
      interval_cases w2
      all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
      · -- w2 = 0
        exact leaf M hN [6, 7, 0, 4, 11, 1, 2, 8, 3, 4, 4, 1] [0, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 6), (2, 0), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 1
        exact leaf M hN [6, 2, 1, 0, 0, 1, 4, 2, 2, 0, 0, 1] [0, 6, 4] [7, 2, 1] [(0, 6), (1, 6), (2, 1), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 5
        exact leaf M hN [6, 2, 5, 0, 0, 1, 4, 2, 2, 0, 0, 1] [0, 6, 4] [7, 2, 5, 1] [(0, 6), (1, 6), (2, 5), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 6
        exact leaf M hN [6, 7, 6, 4, 11, 1, 2, 8, 3, 4, 4, 1] [0, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 6), (2, 6), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 7
        exact leaf M hN [1, 6, 7, 0, 0, 0, 1, 2, 2, 0, 0, 0] [0, 1, 6] [7, 2] [(0, 6), (1, 6), (2, 7), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 8
        exact leaf M hN [1, 6, 8, 0, 0, 0, 1, 2, 2, 0, 0, 0] [0, 1, 6] [7, 2, 8] [(0, 6), (1, 6), (2, 8), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 9
        exact leaf M hN [6, 7, 9, 4, 11, 1, 2, 8, 3, 10, 0, 1] [0, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 6), (2, 9), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 10
        exact leaf M hN [6, 7, 10, 4, 11, 1, 2, 8, 3, 4, 0, 1] [0, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 6), (2, 10), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 11
        exact leaf M hN [6, 2, 11, 0, 0, 1, 4, 2, 2, 0, 0, 1] [0, 6, 4] [7, 2, 11, 1] [(0, 6), (1, 6), (2, 11), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 7
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
      interval_cases w2
      all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
      · -- w2 = 0
        exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 6), (2, 0), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 1
        exact leaf M hN [5, 2, 1, 0, 0, 6, 4, 2, 2, 0, 0, 1] [0, 5, 6, 4] [7, 2, 1] [(0, 7), (1, 6), (2, 1), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 5
        exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 6), (2, 5), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 6
        exact leaf M hN [5, 7, 6, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 6), (2, 6), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 7
        exact leaf M hN [1, 6, 7, 0, 0, 0, 1, 2, 2, 0, 0, 0] [0, 1, 6] [7, 2] [(0, 7), (1, 6), (2, 7), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 8
        exact leaf M hN [1, 6, 8, 0, 0, 0, 1, 2, 2, 0, 0, 0] [0, 1, 6] [7, 2, 8] [(0, 7), (1, 6), (2, 8), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 9
        exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 6), (2, 9), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 10
        exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 6), (2, 10), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 11
        exact leaf M hN [5, 2, 11, 0, 0, 6, 4, 2, 2, 0, 0, 1] [0, 5, 6, 4] [7, 2, 11, 1] [(0, 7), (1, 6), (2, 11), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 8
      exact leaf M hN [8, 2, 4, 9, 11, 1, 1, 2, 3, 10, 0, 1] [0, 8, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 8), (1, 6), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 9
      exact leaf M hN [9, 2, 3, 4, 11, 1, 1, 2, 2, 10, 0, 1] [0, 9, 10] [7, 2, 3, 4, 11, 1] [(0, 9), (1, 6), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 10
      exact leaf M hN [10, 2, 3, 4, 11, 1, 1, 2, 2, 4, 0, 1] [0, 10] [7, 2, 3, 4, 11, 1] [(0, 10), (1, 6), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 11
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
      interval_cases w2
      all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
      · -- w2 = 0
        exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 6), (2, 0), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 1
        exact leaf M hN [5, 2, 1, 0, 0, 6, 4, 2, 2, 0, 0, 1] [0, 5, 6, 4] [7, 2, 1] [(0, 11), (1, 6), (2, 1), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 5
        exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 6), (2, 5), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 6
        exact leaf M hN [5, 7, 6, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 6), (2, 6), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 7
        exact leaf M hN [1, 6, 7, 0, 0, 0, 1, 2, 2, 0, 0, 0] [0, 1, 6] [7, 2] [(0, 11), (1, 6), (2, 7), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 8
        exact leaf M hN [1, 6, 8, 0, 0, 0, 1, 2, 2, 0, 0, 0] [0, 1, 6] [7, 2, 8] [(0, 11), (1, 6), (2, 8), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 9
        exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 6), (2, 9), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 10
        exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 6), (2, 10), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 11
        exact leaf M hN [5, 2, 11, 0, 0, 6, 4, 2, 2, 0, 0, 1] [0, 5, 6, 4] [7, 2, 11, 1] [(0, 11), (1, 6), (2, 11), (6, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w6 = 5
    exact leaf M hN [5, 2, 3, 4, 11, 6, 5, 2, 2, 4, 4, 1] [0, 5, 6] [7, 2, 3, 4, 11, 1] [(1, 6), (6, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w6 = 7
    obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ex 0 (by norm_num)
    interval_cases w0
    all_goals try (first | exact (hn0 rfl).elim | exact (hN0 (by decide)).elim)
    · -- w0 = 2
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 1, 1] [0, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 2), (1, 6), (6, 7), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 6, 3, 9, 0, 0, 1, 2, 2, 10, 2, 0] [0, 1, 6] [7, 2, 3, 9, 10] [(0, 2), (1, 6), (6, 7), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 3, 1] [0, 2, 4] [7, 8, 3, 9, 10] [(0, 2), (1, 6), (6, 7), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 5, 1] [0, 2, 4] [7, 8, 3, 9, 10, 5, 1] [(0, 2), (1, 6), (6, 7), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 6, 1] [0, 2, 4] [7, 8, 3, 9, 10, 6, 1] [(0, 2), (1, 6), (6, 7), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 7, 1] [0, 2, 4] [7, 8, 3, 9, 10] [(0, 2), (1, 6), (6, 7), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 8, 1] [0, 2, 4] [7, 8, 3, 9, 10] [(0, 2), (1, 6), (6, 7), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 9, 1] [0, 2, 4] [7, 8, 3, 9, 10] [(0, 2), (1, 6), (6, 7), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 11, 1] [0, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 2), (1, 6), (6, 7), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 3
      exact leaf M hN [3, 2, 4, 9, 11, 1, 1, 2, 2, 10, 0, 1] [0, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 3), (1, 6), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 4
      obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
      interval_cases w2
      all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
      · -- w2 = 0
        exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 6), (2, 0), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 1
        exact leaf M hN [4, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 1] [(0, 4), (1, 6), (2, 1), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 5
        exact leaf M hN [4, 2, 5, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 5, 1] [(0, 4), (1, 6), (2, 5), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 6
        exact leaf M hN [4, 2, 6, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 6, 1] [(0, 4), (1, 6), (2, 6), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 7
        exact leaf M hN [4, 2, 7, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2] [(0, 4), (1, 6), (2, 7), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 8
        exact leaf M hN [4, 2, 8, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 8] [(0, 4), (1, 6), (2, 8), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 9
        exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 6), (2, 9), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 10
        exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 6), (2, 10), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w2 = 11
        exact leaf M hN [4, 2, 11, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 11, 1] [(0, 4), (1, 6), (2, 11), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 6
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [6, 7, 4, 9, 0, 1, 2, 8, 3, 10, 1, 1] [0, 6, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 6), (1, 6), (6, 7), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 6, 3, 9, 0, 0, 1, 2, 2, 10, 2, 0] [0, 1, 6] [7, 2, 3, 9, 10] [(0, 6), (1, 6), (6, 7), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 3, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(0, 6), (1, 6), (6, 7), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 5, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6] [(0, 6), (1, 6), (6, 7), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 6, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10, 6] [(0, 6), (1, 6), (6, 7), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 7, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(0, 6), (1, 6), (6, 7), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 8, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(0, 6), (1, 6), (6, 7), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 9, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(0, 6), (1, 6), (6, 7), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [6, 7, 4, 9, 0, 1, 2, 8, 3, 10, 11, 1] [0, 6, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 6), (1, 6), (6, 7), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 7
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 1, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 7), (1, 6), (6, 7), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 6, 3, 9, 0, 0, 1, 2, 2, 10, 2, 0] [0, 1, 6] [7, 2, 3, 9, 10] [(0, 7), (1, 6), (6, 7), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 3, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(0, 7), (1, 6), (6, 7), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 5, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6] [(0, 7), (1, 6), (6, 7), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 6, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10, 6] [(0, 7), (1, 6), (6, 7), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 7, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(0, 7), (1, 6), (6, 7), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 8, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(0, 7), (1, 6), (6, 7), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 2, 4, 9, 0, 6, 7, 8, 3, 10, 9, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(0, 7), (1, 6), (6, 7), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 11, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 7), (1, 6), (6, 7), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 8
      exact leaf M hN [8, 2, 4, 9, 11, 1, 1, 2, 3, 10, 0, 1] [0, 8, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 8), (1, 6), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 9
      exact leaf M hN [9, 2, 3, 4, 11, 1, 1, 2, 2, 10, 0, 1] [0, 9, 10] [7, 2, 3, 4, 11, 1] [(0, 9), (1, 6), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 10
      exact leaf M hN [10, 2, 3, 4, 11, 1, 1, 2, 2, 4, 0, 1] [0, 10] [7, 2, 3, 4, 11, 1] [(0, 10), (1, 6), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [11, 2, 3, 4, 1, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 1] [(0, 11), (1, 6), (4, 1), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 6, 3, 4, 2, 0, 1, 2, 2, 4, 4, 0] [0, 1, 6] [7, 2, 3, 4] [(0, 11), (1, 6), (4, 2), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 6, 3, 4, 3, 0, 1, 2, 2, 4, 4, 0] [0, 1, 6] [7, 2, 3, 4] [(0, 11), (1, 6), (4, 3), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [11, 2, 3, 4, 5, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 5, 1] [(0, 11), (1, 6), (4, 5), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [11, 2, 3, 4, 6, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 6, 1] [(0, 11), (1, 6), (4, 6), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 6, 3, 4, 7, 0, 1, 2, 2, 4, 4, 0] [0, 1, 6] [7, 2, 3, 4] [(0, 11), (1, 6), (4, 7), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 6, 3, 4, 8, 0, 1, 2, 2, 4, 4, 0] [0, 1, 6] [7, 2, 3, 4, 8] [(0, 11), (1, 6), (4, 8), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 6, 3, 4, 9, 0, 1, 2, 2, 4, 4, 0] [0, 1, 6] [7, 2, 3, 4, 9] [(0, 11), (1, 6), (4, 9), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 6, 3, 4, 10, 0, 1, 2, 2, 4, 4, 0] [0, 1, 6] [7, 2, 3, 4, 10] [(0, 11), (1, 6), (4, 10), (6, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w6 = 8
    exact leaf M hN [5, 2, 4, 9, 11, 6, 8, 2, 3, 10, 0, 1] [0, 5, 6, 8, 3, 9, 10] [7, 2, 4, 11, 1] [(1, 6), (6, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w6 = 9
    exact leaf M hN [5, 2, 3, 4, 11, 6, 9, 2, 2, 10, 0, 1] [0, 5, 6, 9, 10] [7, 2, 3, 4, 11, 1] [(1, 6), (6, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w6 = 10
    exact leaf M hN [5, 2, 3, 4, 11, 6, 10, 2, 2, 4, 0, 1] [0, 5, 6, 10] [7, 2, 3, 4, 11, 1] [(1, 6), (6, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w6 = 11
    obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
    interval_cases w10
    all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
    · -- w10 = 1
      exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 1, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 1] [(1, 6), (6, 11), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w10 = 2
      exact leaf M hN [1, 6, 3, 9, 0, 0, 1, 2, 2, 10, 2, 0] [0, 1, 6] [7, 2, 3, 9, 10] [(1, 6), (6, 11), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w10 = 3
      exact leaf M hN [1, 2, 4, 9, 0, 0, 0, 8, 3, 10, 3, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(1, 6), (6, 11), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w10 = 5
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ex 11 (by norm_num)
      interval_cases w11
      all_goals try (first | exact (hn11 rfl).elim | exact (hN11 (by decide)).elim)
      · -- w11 = 2
        exact leaf M hN [1, 6, 3, 4, 11, 0, 1, 2, 2, 4, 4, 2] [0, 1, 6] [7, 2, 3, 4, 11] [(1, 6), (6, 11), (10, 5), (11, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 3
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 5, 3] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6, 11] [(1, 6), (6, 11), (10, 5), (11, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 4
        exact leaf M hN [1, 6, 3, 4, 11, 0, 1, 2, 2, 4, 4, 4] [0, 1, 6] [7, 2, 3, 4, 11] [(1, 6), (6, 11), (10, 5), (11, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 5
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 5, 5] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6, 11] [(1, 6), (6, 11), (10, 5), (11, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 6
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 5, 6] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6, 11] [(1, 6), (6, 11), (10, 5), (11, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 7
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 5, 7] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6, 11] [(1, 6), (6, 11), (10, 5), (11, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 8
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 5, 8] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6, 11] [(1, 6), (6, 11), (10, 5), (11, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 9
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 5, 9] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6, 11] [(1, 6), (6, 11), (10, 5), (11, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 10
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 5, 10] [0, 1, 2, 4] [7, 8, 3, 9, 10, 5, 6, 11] [(1, 6), (6, 11), (10, 5), (11, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w10 = 6
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ex 11 (by norm_num)
      interval_cases w11
      all_goals try (first | exact (hn11 rfl).elim | exact (hN11 (by decide)).elim)
      · -- w11 = 2
        exact leaf M hN [1, 6, 3, 4, 11, 0, 1, 2, 2, 4, 4, 2] [0, 1, 6] [7, 2, 3, 4, 11] [(1, 6), (6, 11), (10, 6), (11, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 3
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 6, 3] [0, 1, 2, 4] [7, 8, 3, 9, 10, 6, 11] [(1, 6), (6, 11), (10, 6), (11, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 4
        exact leaf M hN [1, 6, 3, 4, 11, 0, 1, 2, 2, 4, 4, 4] [0, 1, 6] [7, 2, 3, 4, 11] [(1, 6), (6, 11), (10, 6), (11, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 5
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 6, 5] [0, 1, 2, 4] [7, 8, 3, 9, 10, 6, 11, 5] [(1, 6), (6, 11), (10, 6), (11, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 6
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 6, 6] [0, 1, 2, 4] [7, 8, 3, 9, 10, 6, 11] [(1, 6), (6, 11), (10, 6), (11, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 7
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 6, 7] [0, 1, 2, 4] [7, 8, 3, 9, 10, 6, 11] [(1, 6), (6, 11), (10, 6), (11, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 8
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 6, 8] [0, 1, 2, 4] [7, 8, 3, 9, 10, 6, 11] [(1, 6), (6, 11), (10, 6), (11, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 9
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 6, 9] [0, 1, 2, 4] [7, 8, 3, 9, 10, 6, 11] [(1, 6), (6, 11), (10, 6), (11, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 10
        exact leaf M hN [1, 2, 4, 9, 0, 6, 11, 8, 3, 10, 6, 10] [0, 1, 2, 4] [7, 8, 3, 9, 10, 6, 11] [(1, 6), (6, 11), (10, 6), (11, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w10 = 7
      exact leaf M hN [1, 2, 4, 9, 0, 0, 0, 8, 3, 10, 7, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(1, 6), (6, 11), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w10 = 8
      exact leaf M hN [1, 2, 4, 9, 0, 0, 0, 8, 3, 10, 8, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(1, 6), (6, 11), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w10 = 9
      exact leaf M hN [1, 2, 4, 9, 0, 0, 0, 8, 3, 10, 9, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(1, 6), (6, 11), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w10 = 11
      exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 11, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(1, 6), (6, 11), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)

set_option maxHeartbeats 0 in
theorem br_8 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 12 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hw1 : 8 ∈ M.getD 1 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hN : ∀ v : ℕ, v < 12 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have ex := extra M hM
  obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
  interval_cases w2
  all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
  · -- w2 = 0
    exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(1, 8), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w2 = 1
    obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ex 0 (by norm_num)
    interval_cases w0
    all_goals try (first | exact (hn0 rfl).elim | exact (hN0 (by decide)).elim)
    · -- w0 = 2
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ex 11 (by norm_num)
      interval_cases w11
      all_goals try (first | exact (hn11 rfl).elim | exact (hN11 (by decide)).elim)
      · -- w11 = 2
        exact leaf M hN [1, 8, 4, 9, 11, 6, 2, 2, 3, 10, 0, 2] [0, 1, 8, 3, 9, 10] [7, 2, 4, 11] [(0, 2), (1, 8), (2, 1), (11, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 3
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 3] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 2), (1, 8), (2, 1), (11, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 4
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 4] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 2), (1, 8), (2, 1), (11, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 5
        exact leaf M hN [1, 8, 4, 9, 11, 6, 2, 2, 3, 10, 0, 5] [0, 1, 8, 3, 9, 10] [7, 2, 4, 11, 5, 6] [(0, 2), (1, 8), (2, 1), (11, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 6
        exact leaf M hN [1, 8, 4, 9, 11, 6, 2, 2, 3, 10, 0, 6] [0, 1, 8, 3, 9, 10] [7, 2, 4, 11, 6] [(0, 2), (1, 8), (2, 1), (11, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 7
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 7] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 2), (1, 8), (2, 1), (11, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 8
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 8] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 2), (1, 8), (2, 1), (11, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 9
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 9] [0, 1, 2] [7, 8, 3, 4, 11, 9] [(0, 2), (1, 8), (2, 1), (11, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 10
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 10] [0, 1, 2] [7, 8, 3, 4, 11, 10] [(0, 2), (1, 8), (2, 1), (11, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 3
      exact leaf M hN [3, 2, 1, 4, 0, 1, 1, 2, 2, 0, 0, 1] [0, 3, 4] [7, 2, 1] [(0, 3), (1, 8), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 4
      exact leaf M hN [4, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 1] [(0, 4), (1, 8), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 6
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ex 11 (by norm_num)
      interval_cases w11
      all_goals try (first | exact (hn11 rfl).elim | exact (hN11 (by decide)).elim)
      · -- w11 = 2
        exact leaf M hN [1, 8, 4, 9, 11, 6, 2, 2, 3, 10, 0, 2] [0, 1, 8, 3, 9, 10] [7, 2, 4, 11] [(0, 6), (1, 8), (2, 1), (11, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 3
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 3] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 6), (1, 8), (2, 1), (11, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 4
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 4] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 6), (1, 8), (2, 1), (11, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 5
        exact leaf M hN [1, 8, 4, 9, 11, 6, 2, 2, 3, 10, 0, 5] [0, 1, 8, 3, 9, 10] [7, 2, 4, 11, 5, 6] [(0, 6), (1, 8), (2, 1), (11, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 6
        exact leaf M hN [1, 8, 4, 9, 11, 6, 2, 2, 3, 10, 0, 6] [0, 1, 8, 3, 9, 10] [7, 2, 4, 11, 6] [(0, 6), (1, 8), (2, 1), (11, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 7
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 7] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 6), (1, 8), (2, 1), (11, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 8
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 8] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 6), (1, 8), (2, 1), (11, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 9
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 9] [0, 1, 2] [7, 8, 3, 4, 11, 9] [(0, 6), (1, 8), (2, 1), (11, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 10
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 10] [0, 1, 2] [7, 8, 3, 4, 11, 10] [(0, 6), (1, 8), (2, 1), (11, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 7
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ex 11 (by norm_num)
      interval_cases w11
      all_goals try (first | exact (hn11 rfl).elim | exact (hN11 (by decide)).elim)
      · -- w11 = 2
        exact leaf M hN [1, 8, 4, 9, 11, 6, 2, 2, 3, 10, 0, 2] [0, 1, 8, 3, 9, 10] [7, 2, 4, 11] [(0, 7), (1, 8), (2, 1), (11, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 3
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 3] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 7), (1, 8), (2, 1), (11, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 4
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 4] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 7), (1, 8), (2, 1), (11, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 5
        exact leaf M hN [1, 8, 4, 9, 11, 6, 2, 2, 3, 10, 0, 5] [0, 1, 8, 3, 9, 10] [7, 2, 4, 11, 5, 6] [(0, 7), (1, 8), (2, 1), (11, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 6
        exact leaf M hN [1, 8, 4, 9, 11, 6, 2, 2, 3, 10, 0, 6] [0, 1, 8, 3, 9, 10] [7, 2, 4, 11, 6] [(0, 7), (1, 8), (2, 1), (11, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 7
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 7] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 7), (1, 8), (2, 1), (11, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 8
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 8] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 7), (1, 8), (2, 1), (11, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 9
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 9] [0, 1, 2] [7, 8, 3, 4, 11, 9] [(0, 7), (1, 8), (2, 1), (11, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 10
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 10] [0, 1, 2] [7, 8, 3, 4, 11, 10] [(0, 7), (1, 8), (2, 1), (11, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 8
      exact leaf M hN [8, 2, 1, 4, 0, 1, 1, 2, 3, 0, 0, 1] [0, 8, 3, 4] [7, 2, 1] [(0, 8), (1, 8), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 9
      exact leaf M hN [9, 2, 1, 0, 0, 1, 1, 2, 2, 4, 0, 1] [0, 9, 4] [7, 2, 1] [(0, 9), (1, 8), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 10
      exact leaf M hN [10, 2, 3, 4, 11, 1, 1, 2, 2, 4, 0, 1] [0, 10] [7, 2, 3, 4, 11, 1] [(0, 10), (1, 8), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 11
      exact leaf M hN [11, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 0] [0, 11] [7, 2, 1] [(0, 11), (1, 8), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
  · -- w2 = 5
    exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(1, 8), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w2 = 6
    exact leaf M hN [5, 7, 6, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(1, 8), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w2 = 7
    exact leaf M hN [1, 8, 7, 4, 0, 6, 2, 2, 3, 0, 0, 0] [0, 1, 8, 3, 4] [7, 2] [(1, 8), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w2 = 8
    obtain ⟨w8, hw8, hl8, hn8, hN8⟩ := ex 8 (by norm_num)
    interval_cases w8
    all_goals try (first | exact (hn8 rfl).elim | exact (hN8 (by decide)).elim)
    · -- w8 = 0
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 1, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 1] [(1, 8), (2, 8), (8, 0), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 8, 3, 9, 0, 6, 2, 2, 0, 10, 2, 0] [0, 1, 8] [7, 2, 3, 9, 10] [(1, 8), (2, 8), (8, 0), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 2, 4, 9, 0, 0, 0, 8, 3, 10, 3, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(1, 8), (2, 8), (8, 0), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [1, 8, 3, 9, 0, 6, 2, 2, 0, 10, 5, 0] [0, 1, 8] [7, 2, 3, 9, 10, 5, 6] [(1, 8), (2, 8), (8, 0), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [1, 8, 3, 9, 0, 6, 2, 2, 0, 10, 6, 0] [0, 1, 8] [7, 2, 3, 9, 10, 6] [(1, 8), (2, 8), (8, 0), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 2, 4, 9, 0, 0, 0, 8, 3, 10, 7, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(1, 8), (2, 8), (8, 0), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 2, 4, 9, 0, 0, 0, 8, 3, 10, 8, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(1, 8), (2, 8), (8, 0), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 2, 4, 9, 0, 0, 0, 8, 3, 10, 9, 0] [0, 1, 2, 4] [7, 8, 3, 9, 10] [(1, 8), (2, 8), (8, 0), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 11, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(1, 8), (2, 8), (8, 0), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w8 = 1
      exact leaf M hN [5, 7, 4, 0, 0, 6, 2, 8, 1, 0, 0, 1] [0, 5, 6, 2, 4] [7, 8, 1] [(1, 8), (2, 8), (8, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w8 = 4
      exact leaf M hN [5, 7, 3, 9, 11, 6, 2, 8, 4, 10, 0, 1] [0, 5, 6, 2, 3, 9, 10] [7, 8, 4, 11, 1] [(1, 8), (2, 8), (8, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w8 = 5
      obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ex 6 (by norm_num)
      interval_cases w6
      all_goals try (first | exact (hn6 rfl).elim | exact (hN6 (by decide)).elim)
      · -- w6 = 0
        exact leaf M hN [5, 2, 3, 4, 11, 6, 0, 2, 2, 4, 4, 1] [0, 5, 6] [7, 2, 3, 4, 11, 1] [(1, 8), (2, 8), (6, 0), (8, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w6 = 3
        exact leaf M hN [5, 2, 8, 4, 0, 6, 3, 2, 2, 0, 0, 1] [0, 5, 6, 3, 4] [7, 2, 8] [(1, 8), (2, 8), (6, 3), (8, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w6 = 4
        exact leaf M hN [5, 2, 8, 0, 0, 6, 4, 2, 2, 0, 0, 1] [0, 5, 6, 4] [7, 2, 8] [(1, 8), (2, 8), (6, 4), (8, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w6 = 5
        exact leaf M hN [1, 2, 4, 0, 0, 6, 5, 8, 5, 0, 0, 0] [0, 1, 2, 4] [7, 8, 5, 6] [(1, 8), (2, 8), (6, 5), (8, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w6 = 7
        exact leaf M hN [1, 2, 4, 0, 0, 6, 7, 8, 5, 0, 0, 0] [0, 1, 2, 4] [7, 8, 5, 6] [(1, 8), (2, 8), (6, 7), (8, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w6 = 8
        exact leaf M hN [1, 2, 4, 0, 0, 6, 8, 8, 5, 0, 0, 0] [0, 1, 2, 4] [7, 8, 5, 6] [(1, 8), (2, 8), (6, 8), (8, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w6 = 9
        exact leaf M hN [5, 2, 8, 0, 0, 6, 9, 2, 2, 4, 0, 1] [0, 5, 6, 9, 4] [7, 2, 8] [(1, 8), (2, 8), (6, 9), (8, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w6 = 10
        exact leaf M hN [5, 2, 3, 4, 11, 6, 10, 2, 2, 4, 0, 1] [0, 5, 6, 10] [7, 2, 3, 4, 11, 1] [(1, 8), (2, 8), (6, 10), (8, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w6 = 11
        exact leaf M hN [5, 2, 8, 0, 0, 6, 11, 2, 2, 0, 0, 0] [0, 5, 6, 11] [7, 2, 8] [(1, 8), (2, 8), (6, 11), (8, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w8 = 6
      obtain ⟨w6, hw6, hl6, hn6, hN6⟩ := ex 6 (by norm_num)
      interval_cases w6
      all_goals try (first | exact (hn6 rfl).elim | exact (hN6 (by decide)).elim)
      · -- w6 = 0
        exact leaf M hN [5, 2, 3, 4, 11, 6, 0, 2, 2, 4, 4, 1] [0, 5, 6] [7, 2, 3, 4, 11, 1] [(1, 8), (2, 8), (6, 0), (8, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w6 = 3
        exact leaf M hN [5, 2, 8, 4, 0, 6, 3, 2, 2, 0, 0, 1] [0, 5, 6, 3, 4] [7, 2, 8] [(1, 8), (2, 8), (6, 3), (8, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w6 = 4
        exact leaf M hN [5, 2, 8, 0, 0, 6, 4, 2, 2, 0, 0, 1] [0, 5, 6, 4] [7, 2, 8] [(1, 8), (2, 8), (6, 4), (8, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w6 = 5
        exact leaf M hN [1, 2, 4, 0, 0, 6, 5, 8, 6, 0, 0, 0] [0, 1, 2, 4] [7, 8, 6, 5] [(1, 8), (2, 8), (6, 5), (8, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w6 = 7
        exact leaf M hN [1, 2, 4, 0, 0, 6, 7, 8, 6, 0, 0, 0] [0, 1, 2, 4] [7, 8, 6] [(1, 8), (2, 8), (6, 7), (8, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w6 = 8
        exact leaf M hN [1, 2, 4, 0, 0, 6, 8, 8, 6, 0, 0, 0] [0, 1, 2, 4] [7, 8, 6] [(1, 8), (2, 8), (6, 8), (8, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w6 = 9
        exact leaf M hN [5, 2, 8, 0, 0, 6, 9, 2, 2, 4, 0, 1] [0, 5, 6, 9, 4] [7, 2, 8] [(1, 8), (2, 8), (6, 9), (8, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w6 = 10
        exact leaf M hN [5, 2, 3, 4, 11, 6, 10, 2, 2, 4, 0, 1] [0, 5, 6, 10] [7, 2, 3, 4, 11, 1] [(1, 8), (2, 8), (6, 10), (8, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w6 = 11
        exact leaf M hN [5, 2, 8, 0, 0, 6, 11, 2, 2, 0, 0, 0] [0, 5, 6, 11] [7, 2, 8] [(1, 8), (2, 8), (6, 11), (8, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w8 = 7
      exact leaf M hN [1, 2, 4, 0, 0, 0, 0, 8, 7, 0, 0, 0] [0, 1, 2, 4] [7, 8] [(1, 8), (2, 8), (8, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w8 = 9
      obtain ⟨w3, hw3, hl3, hn3, hN3⟩ := ex 3 (by norm_num)
      interval_cases w3
      all_goals try (first | exact (hn3 rfl).elim | exact (hN3 (by decide)).elim)
      · -- w3 = 0
        exact leaf M hN [5, 7, 3, 0, 11, 6, 2, 8, 9, 4, 4, 1] [0, 5, 6, 2, 3] [7, 8, 9, 4, 11, 1] [(1, 8), (2, 8), (3, 0), (8, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w3 = 1
        exact leaf M hN [5, 7, 4, 1, 0, 6, 2, 8, 3, 0, 0, 1] [0, 5, 6, 2, 4] [7, 8, 3, 1] [(1, 8), (2, 8), (3, 1), (8, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w3 = 2
        exact leaf M hN [5, 7, 3, 2, 11, 6, 2, 8, 9, 4, 4, 1] [0, 5, 6, 2, 3] [7, 8, 9, 4, 11, 1] [(1, 8), (2, 8), (3, 2), (8, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w3 = 5
        exact leaf M hN [5, 7, 3, 5, 11, 6, 2, 8, 9, 4, 4, 1] [0, 5, 6, 2, 3] [7, 8, 9, 4, 11, 1] [(1, 8), (2, 8), (3, 5), (8, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w3 = 6
        exact leaf M hN [5, 7, 3, 6, 11, 6, 2, 8, 9, 4, 4, 1] [0, 5, 6, 2, 3] [7, 8, 9, 4, 11, 1] [(1, 8), (2, 8), (3, 6), (8, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w3 = 7
        exact leaf M hN [1, 2, 4, 7, 0, 0, 0, 8, 3, 0, 0, 0] [0, 1, 2, 4] [7, 8, 3] [(1, 8), (2, 8), (3, 7), (8, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w3 = 8
        exact leaf M hN [1, 2, 4, 8, 0, 0, 0, 8, 3, 0, 0, 0] [0, 1, 2, 4] [7, 8, 3] [(1, 8), (2, 8), (3, 8), (8, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w3 = 10
        exact leaf M hN [5, 7, 3, 10, 11, 6, 2, 8, 9, 4, 0, 1] [0, 5, 6, 2, 3, 10] [7, 8, 9, 4, 11, 1] [(1, 8), (2, 8), (3, 10), (8, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w3 = 11
        exact leaf M hN [5, 7, 4, 11, 0, 6, 2, 8, 3, 0, 0, 1] [0, 5, 6, 2, 4] [7, 8, 3, 11, 1] [(1, 8), (2, 8), (3, 11), (8, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w8 = 10
      obtain ⟨w9, hw9, hl9, hn9, hN9⟩ := ex 9 (by norm_num)
      interval_cases w9
      all_goals try (first | exact (hn9 rfl).elim | exact (hN9 (by decide)).elim)
      · -- w9 = 0
        exact leaf M hN [5, 7, 3, 9, 11, 6, 2, 8, 10, 0, 4, 1] [0, 5, 6, 2, 3, 9] [7, 8, 10, 4, 11, 1] [(1, 8), (2, 8), (8, 10), (9, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w9 = 1
        exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 1, 0, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 1] [(1, 8), (2, 8), (8, 10), (9, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w9 = 2
        exact leaf M hN [5, 7, 3, 9, 11, 6, 2, 8, 10, 2, 4, 1] [0, 5, 6, 2, 3, 9] [7, 8, 10, 4, 11, 1] [(1, 8), (2, 8), (8, 10), (9, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w9 = 3
        exact leaf M hN [1, 2, 4, 9, 0, 0, 0, 8, 3, 3, 0, 0] [0, 1, 2, 4] [7, 8, 3, 9] [(1, 8), (2, 8), (8, 10), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w9 = 5
        exact leaf M hN [5, 7, 3, 9, 11, 6, 2, 8, 10, 5, 4, 1] [0, 5, 6, 2, 3, 9] [7, 8, 10, 4, 11, 1] [(1, 8), (2, 8), (8, 10), (9, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w9 = 6
        exact leaf M hN [5, 7, 3, 9, 11, 6, 2, 8, 10, 6, 4, 1] [0, 5, 6, 2, 3, 9] [7, 8, 10, 4, 11, 1] [(1, 8), (2, 8), (8, 10), (9, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w9 = 7
        exact leaf M hN [1, 2, 4, 9, 0, 0, 0, 8, 3, 7, 0, 0] [0, 1, 2, 4] [7, 8, 3, 9] [(1, 8), (2, 8), (8, 10), (9, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w9 = 8
        exact leaf M hN [1, 2, 4, 9, 0, 0, 0, 8, 3, 8, 0, 0] [0, 1, 2, 4] [7, 8, 3, 9] [(1, 8), (2, 8), (8, 10), (9, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w9 = 11
        exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 11, 0, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 11, 1] [(1, 8), (2, 8), (8, 10), (9, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w8 = 11
      exact leaf M hN [5, 7, 4, 0, 0, 6, 2, 8, 11, 0, 0, 1] [0, 5, 6, 2, 4] [7, 8, 11, 1] [(1, 8), (2, 8), (8, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
  · -- w2 = 9
    exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(1, 8), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w2 = 10
    exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(1, 8), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w2 = 11
    obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ex 0 (by norm_num)
    interval_cases w0
    all_goals try (first | exact (hn0 rfl).elim | exact (hN0 (by decide)).elim)
    · -- w0 = 2
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [2, 7, 11, 4, 1, 1, 1, 8, 3, 4, 4, 0] [0, 2, 11] [7, 8, 3, 4, 1] [(0, 2), (1, 8), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 8, 4, 9, 2, 6, 2, 2, 3, 10, 0, 0] [0, 1, 8, 3, 9, 10] [7, 2, 4] [(0, 2), (1, 8), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [2, 7, 11, 4, 3, 1, 1, 8, 3, 4, 4, 0] [0, 2, 11] [7, 8, 3, 4] [(0, 2), (1, 8), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 8, 4, 9, 5, 6, 2, 2, 3, 10, 0, 0] [0, 1, 8, 3, 9, 10] [7, 2, 4, 5, 6] [(0, 2), (1, 8), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 8, 4, 9, 6, 6, 2, 2, 3, 10, 0, 0] [0, 1, 8, 3, 9, 10] [7, 2, 4, 6] [(0, 2), (1, 8), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 8, 4, 9, 7, 6, 2, 2, 3, 10, 0, 0] [0, 1, 8, 3, 9, 10] [7, 2, 4] [(0, 2), (1, 8), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [2, 7, 11, 4, 8, 1, 1, 8, 3, 4, 4, 0] [0, 2, 11] [7, 8, 3, 4] [(0, 2), (1, 8), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [2, 7, 11, 4, 9, 1, 1, 8, 3, 4, 4, 0] [0, 2, 11] [7, 8, 3, 4, 9] [(0, 2), (1, 8), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [2, 7, 11, 4, 10, 1, 1, 8, 3, 4, 4, 0] [0, 2, 11] [7, 8, 3, 4, 10] [(0, 2), (1, 8), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 3
      exact leaf M hN [3, 2, 11, 4, 0, 1, 1, 2, 2, 0, 0, 1] [0, 3, 4] [7, 2, 11, 1] [(0, 3), (1, 8), (2, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 4
      exact leaf M hN [4, 2, 11, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 11, 1] [(0, 4), (1, 8), (2, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 6
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [6, 7, 11, 4, 1, 1, 2, 8, 3, 4, 4, 0] [0, 6, 2, 11] [7, 8, 3, 4, 1] [(0, 6), (1, 8), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 8, 4, 9, 2, 6, 2, 2, 3, 10, 0, 0] [0, 1, 8, 3, 9, 10] [7, 2, 4] [(0, 6), (1, 8), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 2, 11, 4, 3, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4] [(0, 6), (1, 8), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 8, 4, 9, 5, 6, 2, 2, 3, 10, 0, 0] [0, 1, 8, 3, 9, 10] [7, 2, 4, 5, 6] [(0, 6), (1, 8), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 8, 4, 9, 6, 6, 2, 2, 3, 10, 0, 0] [0, 1, 8, 3, 9, 10] [7, 2, 4, 6] [(0, 6), (1, 8), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 8, 4, 9, 7, 6, 2, 2, 3, 10, 0, 0] [0, 1, 8, 3, 9, 10] [7, 2, 4] [(0, 6), (1, 8), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 2, 11, 4, 8, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4] [(0, 6), (1, 8), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 2, 11, 4, 9, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4, 9] [(0, 6), (1, 8), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 2, 11, 4, 10, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4, 10] [(0, 6), (1, 8), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 7
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [5, 7, 11, 4, 1, 6, 2, 8, 3, 4, 4, 0] [0, 5, 6, 2, 11] [7, 8, 3, 4, 1] [(0, 7), (1, 8), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 8, 4, 9, 2, 6, 2, 2, 3, 10, 0, 0] [0, 1, 8, 3, 9, 10] [7, 2, 4] [(0, 7), (1, 8), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 2, 11, 4, 3, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4] [(0, 7), (1, 8), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 8, 4, 9, 5, 6, 2, 2, 3, 10, 0, 0] [0, 1, 8, 3, 9, 10] [7, 2, 4, 5, 6] [(0, 7), (1, 8), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 8, 4, 9, 6, 6, 2, 2, 3, 10, 0, 0] [0, 1, 8, 3, 9, 10] [7, 2, 4, 6] [(0, 7), (1, 8), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 8, 4, 9, 7, 6, 2, 2, 3, 10, 0, 0] [0, 1, 8, 3, 9, 10] [7, 2, 4] [(0, 7), (1, 8), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 2, 11, 4, 8, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4] [(0, 7), (1, 8), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 2, 11, 4, 9, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4, 9] [(0, 7), (1, 8), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 2, 11, 4, 10, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4, 10] [(0, 7), (1, 8), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 8
      exact leaf M hN [8, 2, 11, 4, 0, 1, 1, 2, 3, 0, 0, 1] [0, 8, 3, 4] [7, 2, 11, 1] [(0, 8), (1, 8), (2, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 9
      exact leaf M hN [9, 2, 11, 0, 0, 1, 1, 2, 2, 4, 0, 1] [0, 9, 4] [7, 2, 11, 1] [(0, 9), (1, 8), (2, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 10
      exact leaf M hN [10, 2, 3, 4, 11, 1, 1, 2, 2, 4, 0, 1] [0, 10] [7, 2, 3, 4, 11, 1] [(0, 10), (1, 8), (2, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w0 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [11, 2, 3, 4, 1, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 1] [(0, 11), (1, 8), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 8, 4, 9, 2, 6, 2, 2, 3, 10, 0, 0] [0, 1, 8, 3, 9, 10] [7, 2, 4] [(0, 11), (1, 8), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [11, 2, 3, 4, 3, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4] [(0, 11), (1, 8), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 8, 4, 9, 5, 6, 2, 2, 3, 10, 0, 0] [0, 1, 8, 3, 9, 10] [7, 2, 4, 5, 6] [(0, 11), (1, 8), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 8, 4, 9, 6, 6, 2, 2, 3, 10, 0, 0] [0, 1, 8, 3, 9, 10] [7, 2, 4, 6] [(0, 11), (1, 8), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 8, 4, 9, 7, 6, 2, 2, 3, 10, 0, 0] [0, 1, 8, 3, 9, 10] [7, 2, 4] [(0, 11), (1, 8), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [11, 2, 3, 4, 8, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 8] [(0, 11), (1, 8), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [11, 2, 3, 4, 9, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 9] [(0, 11), (1, 8), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [11, 2, 3, 4, 10, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 10] [(0, 11), (1, 8), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)

set_option maxHeartbeats 0 in
theorem br_9 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 12 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hw1 : 9 ∈ M.getD 1 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hN : ∀ v : ℕ, v < 12 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have ex := extra M hM
  obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ex 0 (by norm_num)
  interval_cases w0
  all_goals try (first | exact (hn0 rfl).elim | exact (hN0 (by decide)).elim)
  · -- w0 = 2
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [2, 7, 0, 4, 11, 1, 1, 8, 3, 4, 4, 1] [0, 2] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 9), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ex 11 (by norm_num)
      interval_cases w11
      all_goals try (first | exact (hn11 rfl).elim | exact (hN11 (by decide)).elim)
      · -- w11 = 2
        exact leaf M hN [1, 9, 3, 4, 11, 6, 2, 2, 2, 10, 0, 2] [0, 1, 9, 10] [7, 2, 3, 4, 11] [(0, 2), (1, 9), (2, 1), (11, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 3
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 3] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 2), (1, 9), (2, 1), (11, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 4
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 4] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 2), (1, 9), (2, 1), (11, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 5
        exact leaf M hN [1, 9, 3, 4, 11, 6, 2, 2, 2, 10, 0, 5] [0, 1, 9, 10] [7, 2, 3, 4, 11, 5, 6] [(0, 2), (1, 9), (2, 1), (11, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 6
        exact leaf M hN [1, 9, 3, 4, 11, 6, 2, 2, 2, 10, 0, 6] [0, 1, 9, 10] [7, 2, 3, 4, 11, 6] [(0, 2), (1, 9), (2, 1), (11, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 7
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 7] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 2), (1, 9), (2, 1), (11, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 8
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 8] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 2), (1, 9), (2, 1), (11, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 9
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 9] [0, 1, 2] [7, 8, 3, 4, 11, 9] [(0, 2), (1, 9), (2, 1), (11, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 10
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 10] [0, 1, 2] [7, 8, 3, 4, 11, 10] [(0, 2), (1, 9), (2, 1), (11, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 9), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [2, 7, 6, 4, 11, 1, 2, 8, 3, 4, 4, 1] [0, 2, 6] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 9), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 9, 7, 0, 0, 6, 2, 2, 2, 4, 0, 0] [0, 1, 9, 4] [7, 2] [(0, 2), (1, 9), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 9, 8, 0, 0, 6, 2, 2, 2, 4, 0, 0] [0, 1, 9, 4] [7, 2, 8] [(0, 2), (1, 9), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [2, 7, 9, 4, 11, 1, 1, 8, 3, 10, 0, 1] [0, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 9), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [2, 7, 10, 4, 11, 1, 1, 8, 3, 4, 0, 1] [0, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 9), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [2, 7, 11, 4, 1, 1, 1, 8, 3, 4, 4, 0] [0, 2, 11] [7, 8, 3, 4, 1] [(0, 2), (1, 9), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 9, 3, 4, 2, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4] [(0, 2), (1, 9), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 9, 3, 4, 3, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4] [(0, 2), (1, 9), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 9, 3, 4, 5, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4, 5, 6] [(0, 2), (1, 9), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 9, 3, 4, 6, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4, 6] [(0, 2), (1, 9), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 9, 3, 4, 7, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4] [(0, 2), (1, 9), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 9, 3, 4, 8, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4, 8] [(0, 2), (1, 9), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [2, 7, 11, 4, 9, 1, 1, 8, 3, 4, 4, 0] [0, 2, 11] [7, 8, 3, 4, 9] [(0, 2), (1, 9), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [2, 7, 11, 4, 10, 1, 1, 8, 3, 4, 4, 0] [0, 2, 11] [7, 8, 3, 4, 10] [(0, 2), (1, 9), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 3
    exact leaf M hN [3, 2, 4, 9, 11, 1, 1, 2, 2, 10, 0, 1] [0, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 3), (1, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 4
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 9), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      exact leaf M hN [4, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 1] [(0, 4), (1, 9), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [4, 2, 5, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 5, 1] [(0, 4), (1, 9), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [4, 2, 6, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 6, 1] [(0, 4), (1, 9), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [4, 2, 7, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2] [(0, 4), (1, 9), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [4, 2, 8, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 8] [(0, 4), (1, 9), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 9), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 9), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      exact leaf M hN [4, 2, 11, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 11, 1] [(0, 4), (1, 9), (2, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 6
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [6, 7, 0, 4, 11, 1, 2, 8, 3, 4, 4, 1] [0, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 9), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ex 11 (by norm_num)
      interval_cases w11
      all_goals try (first | exact (hn11 rfl).elim | exact (hN11 (by decide)).elim)
      · -- w11 = 2
        exact leaf M hN [1, 9, 3, 4, 11, 6, 2, 2, 2, 10, 0, 2] [0, 1, 9, 10] [7, 2, 3, 4, 11] [(0, 6), (1, 9), (2, 1), (11, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 3
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 3] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 6), (1, 9), (2, 1), (11, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 4
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 4] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 6), (1, 9), (2, 1), (11, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 5
        exact leaf M hN [1, 9, 3, 4, 11, 6, 2, 2, 2, 10, 0, 5] [0, 1, 9, 10] [7, 2, 3, 4, 11, 5, 6] [(0, 6), (1, 9), (2, 1), (11, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 6
        exact leaf M hN [1, 9, 3, 4, 11, 6, 2, 2, 2, 10, 0, 6] [0, 1, 9, 10] [7, 2, 3, 4, 11, 6] [(0, 6), (1, 9), (2, 1), (11, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 7
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 7] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 6), (1, 9), (2, 1), (11, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 8
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 8] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 6), (1, 9), (2, 1), (11, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 9
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 9] [0, 1, 2] [7, 8, 3, 4, 11, 9] [(0, 6), (1, 9), (2, 1), (11, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 10
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 10] [0, 1, 2] [7, 8, 3, 4, 11, 10] [(0, 6), (1, 9), (2, 1), (11, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 9), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [6, 7, 6, 4, 11, 1, 2, 8, 3, 4, 4, 1] [0, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 9), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 9, 7, 0, 0, 6, 2, 2, 2, 4, 0, 0] [0, 1, 9, 4] [7, 2] [(0, 6), (1, 9), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 9, 8, 0, 0, 6, 2, 2, 2, 4, 0, 0] [0, 1, 9, 4] [7, 2, 8] [(0, 6), (1, 9), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [6, 7, 9, 4, 11, 1, 2, 8, 3, 10, 0, 1] [0, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 9), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [6, 7, 10, 4, 11, 1, 2, 8, 3, 4, 0, 1] [0, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 9), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [6, 7, 11, 4, 1, 1, 2, 8, 3, 4, 4, 0] [0, 6, 2, 11] [7, 8, 3, 4, 1] [(0, 6), (1, 9), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 9, 3, 4, 2, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4] [(0, 6), (1, 9), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 9, 3, 4, 3, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4] [(0, 6), (1, 9), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 9, 3, 4, 5, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4, 5, 6] [(0, 6), (1, 9), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 9, 3, 4, 6, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4, 6] [(0, 6), (1, 9), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 9, 3, 4, 7, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4] [(0, 6), (1, 9), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 9, 3, 4, 8, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4, 8] [(0, 6), (1, 9), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 2, 11, 4, 9, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4, 9] [(0, 6), (1, 9), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 2, 11, 4, 10, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4, 10] [(0, 6), (1, 9), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 7
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 9), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ex 11 (by norm_num)
      interval_cases w11
      all_goals try (first | exact (hn11 rfl).elim | exact (hN11 (by decide)).elim)
      · -- w11 = 2
        exact leaf M hN [1, 9, 3, 4, 11, 6, 2, 2, 2, 10, 0, 2] [0, 1, 9, 10] [7, 2, 3, 4, 11] [(0, 7), (1, 9), (2, 1), (11, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 3
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 3] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 7), (1, 9), (2, 1), (11, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 4
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 4] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 7), (1, 9), (2, 1), (11, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 5
        exact leaf M hN [1, 9, 3, 4, 11, 6, 2, 2, 2, 10, 0, 5] [0, 1, 9, 10] [7, 2, 3, 4, 11, 5, 6] [(0, 7), (1, 9), (2, 1), (11, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 6
        exact leaf M hN [1, 9, 3, 4, 11, 6, 2, 2, 2, 10, 0, 6] [0, 1, 9, 10] [7, 2, 3, 4, 11, 6] [(0, 7), (1, 9), (2, 1), (11, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 7
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 7] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 7), (1, 9), (2, 1), (11, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 8
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 8] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 7), (1, 9), (2, 1), (11, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 9
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 9] [0, 1, 2] [7, 8, 3, 4, 11, 9] [(0, 7), (1, 9), (2, 1), (11, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 10
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 10] [0, 1, 2] [7, 8, 3, 4, 11, 10] [(0, 7), (1, 9), (2, 1), (11, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 9), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [5, 7, 6, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 9), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 9, 7, 0, 0, 6, 2, 2, 2, 4, 0, 0] [0, 1, 9, 4] [7, 2] [(0, 7), (1, 9), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 9, 8, 0, 0, 6, 2, 2, 2, 4, 0, 0] [0, 1, 9, 4] [7, 2, 8] [(0, 7), (1, 9), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 9), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 9), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [5, 7, 11, 4, 1, 6, 2, 8, 3, 4, 4, 0] [0, 5, 6, 2, 11] [7, 8, 3, 4, 1] [(0, 7), (1, 9), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 9, 3, 4, 2, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4] [(0, 7), (1, 9), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 9, 3, 4, 3, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4] [(0, 7), (1, 9), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 9, 3, 4, 5, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4, 5, 6] [(0, 7), (1, 9), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 9, 3, 4, 6, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4, 6] [(0, 7), (1, 9), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 9, 3, 4, 7, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4] [(0, 7), (1, 9), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 9, 3, 4, 8, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4, 8] [(0, 7), (1, 9), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 2, 11, 4, 9, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4, 9] [(0, 7), (1, 9), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 2, 11, 4, 10, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4, 10] [(0, 7), (1, 9), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 8
    exact leaf M hN [8, 2, 4, 9, 11, 1, 1, 2, 3, 10, 0, 1] [0, 8, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 8), (1, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 9
    exact leaf M hN [9, 2, 3, 4, 11, 1, 1, 2, 2, 10, 0, 1] [0, 9, 10] [7, 2, 3, 4, 11, 1] [(0, 9), (1, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 10
    exact leaf M hN [10, 2, 3, 4, 11, 1, 1, 2, 2, 4, 0, 1] [0, 10] [7, 2, 3, 4, 11, 1] [(0, 10), (1, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 11
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 9), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      exact leaf M hN [11, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 0] [0, 11] [7, 2, 1] [(0, 11), (1, 9), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 9), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [5, 7, 6, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 9), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 9, 7, 0, 0, 6, 2, 2, 2, 4, 0, 0] [0, 1, 9, 4] [7, 2] [(0, 11), (1, 9), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 9, 8, 0, 0, 6, 2, 2, 2, 4, 0, 0] [0, 1, 9, 4] [7, 2, 8] [(0, 11), (1, 9), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 9), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 9), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [11, 2, 3, 4, 1, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 1] [(0, 11), (1, 9), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 9, 3, 4, 2, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4] [(0, 11), (1, 9), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 9, 3, 4, 3, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4] [(0, 11), (1, 9), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 9, 3, 4, 5, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4, 5, 6] [(0, 11), (1, 9), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 9, 3, 4, 6, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4, 6] [(0, 11), (1, 9), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 9, 3, 4, 7, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4] [(0, 11), (1, 9), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 9, 3, 4, 8, 6, 2, 2, 2, 10, 0, 0] [0, 1, 9, 10] [7, 2, 3, 4, 8] [(0, 11), (1, 9), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [11, 2, 3, 4, 9, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 9] [(0, 11), (1, 9), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [11, 2, 3, 4, 10, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 10] [(0, 11), (1, 9), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)

set_option maxHeartbeats 0 in
theorem br_10 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 12 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hw1 : 10 ∈ M.getD 1 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hN : ∀ v : ℕ, v < 12 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have ex := extra M hM
  obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ex 0 (by norm_num)
  interval_cases w0
  all_goals try (first | exact (hn0 rfl).elim | exact (hN0 (by decide)).elim)
  · -- w0 = 2
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [2, 7, 0, 4, 11, 1, 1, 8, 3, 4, 4, 1] [0, 2] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 10), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ex 11 (by norm_num)
      interval_cases w11
      all_goals try (first | exact (hn11 rfl).elim | exact (hN11 (by decide)).elim)
      · -- w11 = 2
        exact leaf M hN [1, 10, 3, 4, 11, 6, 2, 2, 2, 4, 0, 2] [0, 1, 10] [7, 2, 3, 4, 11] [(0, 2), (1, 10), (2, 1), (11, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 3
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 3] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 2), (1, 10), (2, 1), (11, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 4
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 4] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 2), (1, 10), (2, 1), (11, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 5
        exact leaf M hN [1, 10, 3, 4, 11, 6, 2, 2, 2, 4, 0, 5] [0, 1, 10] [7, 2, 3, 4, 11, 5, 6] [(0, 2), (1, 10), (2, 1), (11, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 6
        exact leaf M hN [1, 10, 3, 4, 11, 6, 2, 2, 2, 4, 0, 6] [0, 1, 10] [7, 2, 3, 4, 11, 6] [(0, 2), (1, 10), (2, 1), (11, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 7
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 7] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 2), (1, 10), (2, 1), (11, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 8
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 8] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 2), (1, 10), (2, 1), (11, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 9
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 9] [0, 1, 2] [7, 8, 3, 4, 11, 9] [(0, 2), (1, 10), (2, 1), (11, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 10
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 10] [0, 1, 2] [7, 8, 3, 4, 11, 10] [(0, 2), (1, 10), (2, 1), (11, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 10), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [2, 7, 6, 4, 11, 1, 2, 8, 3, 4, 4, 1] [0, 2, 6] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 10), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 10, 7, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 10] [7, 2] [(0, 2), (1, 10), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 10, 8, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 10] [7, 2, 8] [(0, 2), (1, 10), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [2, 7, 9, 4, 11, 1, 1, 8, 3, 10, 0, 1] [0, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 10), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [2, 7, 10, 4, 11, 1, 1, 8, 3, 4, 0, 1] [0, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 10), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [2, 7, 11, 4, 1, 1, 1, 8, 3, 4, 4, 0] [0, 2, 11] [7, 8, 3, 4, 1] [(0, 2), (1, 10), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 10, 3, 4, 2, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4] [(0, 2), (1, 10), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 10, 3, 4, 3, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4] [(0, 2), (1, 10), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 10, 3, 4, 5, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4, 5, 6] [(0, 2), (1, 10), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 10, 3, 4, 6, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4, 6] [(0, 2), (1, 10), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 10, 3, 4, 7, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4] [(0, 2), (1, 10), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 10, 3, 4, 8, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4, 8] [(0, 2), (1, 10), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 10, 3, 4, 9, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4, 9] [(0, 2), (1, 10), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [2, 7, 11, 4, 10, 1, 1, 8, 3, 4, 4, 0] [0, 2, 11] [7, 8, 3, 4, 10] [(0, 2), (1, 10), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 3
    exact leaf M hN [3, 2, 4, 9, 11, 1, 1, 2, 2, 10, 0, 1] [0, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 3), (1, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 4
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 10), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      exact leaf M hN [4, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 1] [(0, 4), (1, 10), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [4, 2, 5, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 5, 1] [(0, 4), (1, 10), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [4, 2, 6, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 6, 1] [(0, 4), (1, 10), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [4, 2, 7, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2] [(0, 4), (1, 10), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [4, 2, 8, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 8] [(0, 4), (1, 10), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 10), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 10), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      exact leaf M hN [4, 2, 11, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 11, 1] [(0, 4), (1, 10), (2, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 6
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [6, 7, 0, 4, 11, 1, 2, 8, 3, 4, 4, 1] [0, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 10), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ex 11 (by norm_num)
      interval_cases w11
      all_goals try (first | exact (hn11 rfl).elim | exact (hN11 (by decide)).elim)
      · -- w11 = 2
        exact leaf M hN [1, 10, 3, 4, 11, 6, 2, 2, 2, 4, 0, 2] [0, 1, 10] [7, 2, 3, 4, 11] [(0, 6), (1, 10), (2, 1), (11, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 3
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 3] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 6), (1, 10), (2, 1), (11, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 4
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 4] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 6), (1, 10), (2, 1), (11, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 5
        exact leaf M hN [1, 10, 3, 4, 11, 6, 2, 2, 2, 4, 0, 5] [0, 1, 10] [7, 2, 3, 4, 11, 5, 6] [(0, 6), (1, 10), (2, 1), (11, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 6
        exact leaf M hN [1, 10, 3, 4, 11, 6, 2, 2, 2, 4, 0, 6] [0, 1, 10] [7, 2, 3, 4, 11, 6] [(0, 6), (1, 10), (2, 1), (11, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 7
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 7] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 6), (1, 10), (2, 1), (11, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 8
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 8] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 6), (1, 10), (2, 1), (11, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 9
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 9] [0, 1, 2] [7, 8, 3, 4, 11, 9] [(0, 6), (1, 10), (2, 1), (11, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 10
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 10] [0, 1, 2] [7, 8, 3, 4, 11, 10] [(0, 6), (1, 10), (2, 1), (11, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 10), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [6, 7, 6, 4, 11, 1, 2, 8, 3, 4, 4, 1] [0, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 10), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 10, 7, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 10] [7, 2] [(0, 6), (1, 10), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 10, 8, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 10] [7, 2, 8] [(0, 6), (1, 10), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [6, 7, 9, 4, 11, 1, 2, 8, 3, 10, 0, 1] [0, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 10), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [6, 7, 10, 4, 11, 1, 2, 8, 3, 4, 0, 1] [0, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 10), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [6, 7, 11, 4, 1, 1, 2, 8, 3, 4, 4, 0] [0, 6, 2, 11] [7, 8, 3, 4, 1] [(0, 6), (1, 10), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 10, 3, 4, 2, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4] [(0, 6), (1, 10), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 10, 3, 4, 3, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4] [(0, 6), (1, 10), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 10, 3, 4, 5, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4, 5, 6] [(0, 6), (1, 10), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 10, 3, 4, 6, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4, 6] [(0, 6), (1, 10), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 10, 3, 4, 7, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4] [(0, 6), (1, 10), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 10, 3, 4, 8, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4, 8] [(0, 6), (1, 10), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 10, 3, 4, 9, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4, 9] [(0, 6), (1, 10), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 2, 11, 4, 10, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4, 10] [(0, 6), (1, 10), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 7
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 10), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w11, hw11, hl11, hn11, hN11⟩ := ex 11 (by norm_num)
      interval_cases w11
      all_goals try (first | exact (hn11 rfl).elim | exact (hN11 (by decide)).elim)
      · -- w11 = 2
        exact leaf M hN [1, 10, 3, 4, 11, 6, 2, 2, 2, 4, 0, 2] [0, 1, 10] [7, 2, 3, 4, 11] [(0, 7), (1, 10), (2, 1), (11, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 3
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 3] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 7), (1, 10), (2, 1), (11, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 4
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 4] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 7), (1, 10), (2, 1), (11, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 5
        exact leaf M hN [1, 10, 3, 4, 11, 6, 2, 2, 2, 4, 0, 5] [0, 1, 10] [7, 2, 3, 4, 11, 5, 6] [(0, 7), (1, 10), (2, 1), (11, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 6
        exact leaf M hN [1, 10, 3, 4, 11, 6, 2, 2, 2, 4, 0, 6] [0, 1, 10] [7, 2, 3, 4, 11, 6] [(0, 7), (1, 10), (2, 1), (11, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 7
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 7] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 7), (1, 10), (2, 1), (11, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 8
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 8] [0, 1, 2] [7, 8, 3, 4, 11] [(0, 7), (1, 10), (2, 1), (11, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 9
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 9] [0, 1, 2] [7, 8, 3, 4, 11, 9] [(0, 7), (1, 10), (2, 1), (11, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w11 = 10
        exact leaf M hN [1, 2, 1, 4, 11, 0, 0, 8, 3, 4, 4, 10] [0, 1, 2] [7, 8, 3, 4, 11, 10] [(0, 7), (1, 10), (2, 1), (11, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 10), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [5, 7, 6, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 10), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 10, 7, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 10] [7, 2] [(0, 7), (1, 10), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 10, 8, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 10] [7, 2, 8] [(0, 7), (1, 10), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 10), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 10), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [5, 7, 11, 4, 1, 6, 2, 8, 3, 4, 4, 0] [0, 5, 6, 2, 11] [7, 8, 3, 4, 1] [(0, 7), (1, 10), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 10, 3, 4, 2, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4] [(0, 7), (1, 10), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 10, 3, 4, 3, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4] [(0, 7), (1, 10), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 10, 3, 4, 5, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4, 5, 6] [(0, 7), (1, 10), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 10, 3, 4, 6, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4, 6] [(0, 7), (1, 10), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 10, 3, 4, 7, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4] [(0, 7), (1, 10), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 10, 3, 4, 8, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4, 8] [(0, 7), (1, 10), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 10, 3, 4, 9, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4, 9] [(0, 7), (1, 10), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 2, 11, 4, 10, 0, 0, 8, 3, 4, 4, 0] [0, 1, 2, 11] [7, 8, 3, 4, 10] [(0, 7), (1, 10), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 8
    exact leaf M hN [8, 2, 4, 9, 11, 1, 1, 2, 3, 10, 0, 1] [0, 8, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 8), (1, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 9
    exact leaf M hN [9, 2, 3, 4, 11, 1, 1, 2, 2, 10, 0, 1] [0, 9, 10] [7, 2, 3, 4, 11, 1] [(0, 9), (1, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 10
    exact leaf M hN [10, 2, 3, 4, 11, 1, 1, 2, 2, 4, 0, 1] [0, 10] [7, 2, 3, 4, 11, 1] [(0, 10), (1, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 11
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 10), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      exact leaf M hN [11, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 0] [0, 11] [7, 2, 1] [(0, 11), (1, 10), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 10), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [5, 7, 6, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 10), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 10, 7, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 10] [7, 2] [(0, 11), (1, 10), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 10, 8, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 10] [7, 2, 8] [(0, 11), (1, 10), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 10), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 10), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [11, 2, 3, 4, 1, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 1] [(0, 11), (1, 10), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 10, 3, 4, 2, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4] [(0, 11), (1, 10), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 10, 3, 4, 3, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4] [(0, 11), (1, 10), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 10, 3, 4, 5, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4, 5, 6] [(0, 11), (1, 10), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 10, 3, 4, 6, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4, 6] [(0, 11), (1, 10), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 10, 3, 4, 7, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4] [(0, 11), (1, 10), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 10, 3, 4, 8, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4, 8] [(0, 11), (1, 10), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 10, 3, 4, 9, 6, 2, 2, 2, 4, 0, 0] [0, 1, 10] [7, 2, 3, 4, 9] [(0, 11), (1, 10), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [11, 2, 3, 4, 10, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 10] [(0, 11), (1, 10), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)

set_option maxHeartbeats 0 in
theorem br_11 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 12 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hw1 : 11 ∈ M.getD 1 []) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hN : ∀ v : ℕ, v < 12 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have ex := extra M hM
  obtain ⟨w0, hw0, hl0, hn0, hN0⟩ := ex 0 (by norm_num)
  interval_cases w0
  all_goals try (first | exact (hn0 rfl).elim | exact (hN0 (by decide)).elim)
  · -- w0 = 2
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [2, 7, 0, 4, 11, 1, 1, 8, 3, 4, 4, 1] [0, 2] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 11), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 1, 1] [0, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 2), (1, 11), (2, 1), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 11, 3, 9, 0, 6, 2, 2, 2, 10, 2, 0] [0, 1, 11] [7, 2, 3, 9, 10] [(0, 2), (1, 11), (2, 1), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 3, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 2), (1, 11), (2, 1), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 5, 1] [0, 2, 4] [7, 8, 3, 9, 10, 5, 1] [(0, 2), (1, 11), (2, 1), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 6, 1] [0, 2, 4] [7, 8, 3, 9, 10, 6, 1] [(0, 2), (1, 11), (2, 1), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 7, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 2), (1, 11), (2, 1), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 8, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 2), (1, 11), (2, 1), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 9, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 2), (1, 11), (2, 1), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [2, 7, 4, 9, 0, 1, 1, 8, 3, 10, 11, 1] [0, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 2), (1, 11), (2, 1), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 11), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [2, 7, 6, 4, 11, 1, 2, 8, 3, 4, 4, 1] [0, 2, 6] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 11), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 11, 7, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 11] [7, 2] [(0, 2), (1, 11), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 11, 8, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 11] [7, 2, 8] [(0, 2), (1, 11), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [2, 7, 9, 4, 11, 1, 1, 8, 3, 10, 0, 1] [0, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 11), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [2, 7, 10, 4, 11, 1, 1, 8, 3, 4, 0, 1] [0, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 2), (1, 11), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [2, 7, 11, 4, 1, 1, 1, 8, 3, 4, 4, 0] [0, 2, 11] [7, 8, 3, 4, 1] [(0, 2), (1, 11), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 11, 3, 4, 2, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4] [(0, 2), (1, 11), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 11, 3, 4, 3, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4] [(0, 2), (1, 11), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 11, 3, 4, 5, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4, 5, 6] [(0, 2), (1, 11), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 11, 3, 4, 6, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4, 6] [(0, 2), (1, 11), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 11, 3, 4, 7, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4] [(0, 2), (1, 11), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 11, 3, 4, 8, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4, 8] [(0, 2), (1, 11), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 11, 3, 4, 9, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4, 9] [(0, 2), (1, 11), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 11, 3, 4, 10, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4, 10] [(0, 2), (1, 11), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 3
    exact leaf M hN [3, 2, 4, 9, 11, 1, 1, 2, 2, 10, 0, 1] [0, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 3), (1, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 4
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 11), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      exact leaf M hN [4, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 1] [(0, 4), (1, 11), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [4, 2, 5, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 5, 1] [(0, 4), (1, 11), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [4, 2, 6, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 6, 1] [(0, 4), (1, 11), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [4, 2, 7, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2] [(0, 4), (1, 11), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [4, 2, 8, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 8] [(0, 4), (1, 11), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 11), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 4), (1, 11), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      exact leaf M hN [4, 2, 11, 0, 0, 1, 1, 2, 2, 0, 0, 1] [0, 4] [7, 2, 11, 1] [(0, 4), (1, 11), (2, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 6
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [6, 7, 0, 4, 11, 1, 2, 8, 3, 4, 4, 1] [0, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 11), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [6, 7, 4, 9, 0, 1, 2, 8, 3, 10, 1, 1] [0, 6, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 6), (1, 11), (2, 1), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 11, 3, 9, 0, 6, 2, 2, 2, 10, 2, 0] [0, 1, 11] [7, 2, 3, 9, 10] [(0, 6), (1, 11), (2, 1), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 3, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 6), (1, 11), (2, 1), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [6, 7, 4, 9, 0, 1, 2, 8, 3, 10, 5, 1] [0, 6, 2, 4] [7, 8, 3, 9, 10, 5, 1] [(0, 6), (1, 11), (2, 1), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [1, 11, 3, 9, 0, 6, 2, 2, 2, 10, 6, 0] [0, 1, 11] [7, 2, 3, 9, 10, 6] [(0, 6), (1, 11), (2, 1), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 7, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 6), (1, 11), (2, 1), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 8, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 6), (1, 11), (2, 1), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 9, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 6), (1, 11), (2, 1), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [6, 7, 4, 9, 0, 1, 2, 8, 3, 10, 11, 1] [0, 6, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 6), (1, 11), (2, 1), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 11), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [6, 7, 6, 4, 11, 1, 2, 8, 3, 4, 4, 1] [0, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 11), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 11, 7, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 11] [7, 2] [(0, 6), (1, 11), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 11, 8, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 11] [7, 2, 8] [(0, 6), (1, 11), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [6, 7, 9, 4, 11, 1, 2, 8, 3, 10, 0, 1] [0, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 11), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [6, 7, 10, 4, 11, 1, 2, 8, 3, 4, 0, 1] [0, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 6), (1, 11), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [6, 7, 11, 4, 1, 1, 2, 8, 3, 4, 4, 0] [0, 6, 2, 11] [7, 8, 3, 4, 1] [(0, 6), (1, 11), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 11, 3, 4, 2, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4] [(0, 6), (1, 11), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 11, 3, 4, 3, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4] [(0, 6), (1, 11), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 11, 3, 4, 5, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4, 5, 6] [(0, 6), (1, 11), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 11, 3, 4, 6, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4, 6] [(0, 6), (1, 11), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 11, 3, 4, 7, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4] [(0, 6), (1, 11), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 11, 3, 4, 8, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4, 8] [(0, 6), (1, 11), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 11, 3, 4, 9, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4, 9] [(0, 6), (1, 11), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 11, 3, 4, 10, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4, 10] [(0, 6), (1, 11), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 7
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 11), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      obtain ⟨w10, hw10, hl10, hn10, hN10⟩ := ex 10 (by norm_num)
      interval_cases w10
      all_goals try (first | exact (hn10 rfl).elim | exact (hN10 (by decide)).elim)
      · -- w10 = 1
        exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 1, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 1] [(0, 7), (1, 11), (2, 1), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 2
        exact leaf M hN [1, 11, 3, 9, 0, 6, 2, 2, 2, 10, 2, 0] [0, 1, 11] [7, 2, 3, 9, 10] [(0, 7), (1, 11), (2, 1), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 3
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 3, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 7), (1, 11), (2, 1), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 5
        exact leaf M hN [1, 11, 3, 9, 0, 6, 2, 2, 2, 10, 5, 0] [0, 1, 11] [7, 2, 3, 9, 10, 5, 6] [(0, 7), (1, 11), (2, 1), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 6
        exact leaf M hN [1, 11, 3, 9, 0, 6, 2, 2, 2, 10, 6, 0] [0, 1, 11] [7, 2, 3, 9, 10, 6] [(0, 7), (1, 11), (2, 1), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 7
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 7, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 7), (1, 11), (2, 1), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 8
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 8, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 7), (1, 11), (2, 1), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 9
        exact leaf M hN [1, 2, 1, 9, 0, 0, 0, 8, 3, 10, 9, 0] [0, 1, 2] [7, 8, 3, 9, 10] [(0, 7), (1, 11), (2, 1), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w10 = 11
        exact leaf M hN [5, 7, 4, 9, 0, 6, 2, 8, 3, 10, 11, 1] [0, 5, 6, 2, 4] [7, 8, 3, 9, 10, 11, 1] [(0, 7), (1, 11), (2, 1), (10, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 11), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [5, 7, 6, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 11), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [1, 11, 7, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 11] [7, 2] [(0, 7), (1, 11), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [1, 11, 8, 0, 0, 6, 2, 2, 2, 0, 0, 0] [0, 1, 11] [7, 2, 8] [(0, 7), (1, 11), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 11), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 7), (1, 11), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [5, 7, 11, 4, 1, 6, 2, 8, 3, 4, 4, 0] [0, 5, 6, 2, 11] [7, 8, 3, 4, 1] [(0, 7), (1, 11), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [1, 11, 3, 4, 2, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4] [(0, 7), (1, 11), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [1, 11, 3, 4, 3, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4] [(0, 7), (1, 11), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [1, 11, 3, 4, 5, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4, 5, 6] [(0, 7), (1, 11), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [1, 11, 3, 4, 6, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4, 6] [(0, 7), (1, 11), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [1, 11, 3, 4, 7, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4] [(0, 7), (1, 11), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [1, 11, 3, 4, 8, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4, 8] [(0, 7), (1, 11), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [1, 11, 3, 4, 9, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4, 9] [(0, 7), (1, 11), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [1, 11, 3, 4, 10, 6, 2, 2, 2, 4, 4, 0] [0, 1, 11] [7, 2, 3, 4, 10] [(0, 7), (1, 11), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
  · -- w0 = 8
    exact leaf M hN [8, 2, 4, 9, 11, 1, 1, 2, 3, 10, 0, 1] [0, 8, 3, 9, 10] [7, 2, 4, 11, 1] [(0, 8), (1, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 9
    exact leaf M hN [9, 2, 3, 4, 11, 1, 1, 2, 2, 10, 0, 1] [0, 9, 10] [7, 2, 3, 4, 11, 1] [(0, 9), (1, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 10
    exact leaf M hN [10, 2, 3, 4, 11, 1, 1, 2, 2, 4, 0, 1] [0, 10] [7, 2, 3, 4, 11, 1] [(0, 10), (1, 11)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption) (by decide)
  · -- w0 = 11
    obtain ⟨w2, hw2, hl2, hn2, hN2⟩ := ex 2 (by norm_num)
    interval_cases w2
    all_goals try (first | exact (hn2 rfl).elim | exact (hN2 (by decide)).elim)
    · -- w2 = 0
      exact leaf M hN [5, 7, 0, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 11), (2, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 1
      exact leaf M hN [11, 2, 1, 0, 0, 1, 1, 2, 2, 0, 0, 0] [0, 11] [7, 2, 1] [(0, 11), (1, 11), (2, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 5
      exact leaf M hN [5, 7, 5, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 11), (2, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 6
      exact leaf M hN [5, 7, 6, 4, 11, 6, 2, 8, 3, 4, 4, 1] [0, 5, 6, 2] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 11), (2, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 7
      exact leaf M hN [11, 2, 7, 0, 0, 1, 1, 2, 2, 0, 0, 0] [0, 11] [7, 2] [(0, 11), (1, 11), (2, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 8
      exact leaf M hN [11, 2, 8, 0, 0, 1, 1, 2, 2, 0, 0, 0] [0, 11] [7, 2, 8] [(0, 11), (1, 11), (2, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 9
      exact leaf M hN [5, 7, 9, 4, 11, 6, 2, 8, 3, 10, 0, 1] [0, 5, 6, 2, 9, 10] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 11), (2, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 10
      exact leaf M hN [5, 7, 10, 4, 11, 6, 2, 8, 3, 4, 0, 1] [0, 5, 6, 2, 10] [7, 8, 3, 4, 11, 1] [(0, 11), (1, 11), (2, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption) (by decide)
    · -- w2 = 11
      obtain ⟨w4, hw4, hl4, hn4, hN4⟩ := ex 4 (by norm_num)
      interval_cases w4
      all_goals try (first | exact (hn4 rfl).elim | exact (hN4 (by decide)).elim)
      · -- w4 = 1
        exact leaf M hN [11, 2, 3, 4, 1, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 1] [(0, 11), (1, 11), (2, 11), (4, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 2
        exact leaf M hN [11, 2, 3, 4, 2, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4] [(0, 11), (1, 11), (2, 11), (4, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 3
        exact leaf M hN [11, 2, 3, 4, 3, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4] [(0, 11), (1, 11), (2, 11), (4, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 5
        exact leaf M hN [11, 2, 3, 4, 5, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 5, 1] [(0, 11), (1, 11), (2, 11), (4, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 6
        exact leaf M hN [11, 2, 3, 4, 6, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 6, 1] [(0, 11), (1, 11), (2, 11), (4, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 7
        exact leaf M hN [11, 2, 3, 4, 7, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4] [(0, 11), (1, 11), (2, 11), (4, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 8
        exact leaf M hN [11, 2, 3, 4, 8, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 8] [(0, 11), (1, 11), (2, 11), (4, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 9
        exact leaf M hN [11, 2, 3, 4, 9, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 9] [(0, 11), (1, 11), (2, 11), (4, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)
      · -- w4 = 10
        exact leaf M hN [11, 2, 3, 4, 10, 1, 1, 2, 2, 4, 4, 0] [0, 11] [7, 2, 3, 4, 10] [(0, 11), (1, 11), (2, 11), (4, 10)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> assumption) (by decide)

set_option maxHeartbeats 0 in
theorem main (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 12 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have ex := extra M hM
  obtain ⟨w1, hw1, hl1, hn1, hN1⟩ := ex 1 (by norm_num)
  interval_cases w1
  all_goals try (first | exact (hn1 rfl).elim | exact (hN1 (by decide)).elim)
  · exact br_0 M hM hw1
  · exact br_3 M hM hw1
  · exact br_4 M hM hw1
  · exact br_5 M hM hw1
  · exact br_6 M hM hw1
  · exact br_8 M hM hw1
  · exact br_9 M hM hw1
  · exact br_10 M hM hw1
  · exact br_11 M hM hw1

end PEqualNP.Outside.L_lib_28740_aux

theorem PEqualNP.Outside.L_lib_28740 : let N : List (List ℕ) := [[1, 5], [2, 7], [3, 4], [4, 9], [0, 11], [1, 6], [1, 2], [2, 8], [2, 3], [4, 10], [0, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 12 →
  (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28740_aux.main M hM
