import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28737_aux

theorem extra (l : List ℕ) (a b : ℕ) (h : 3 ≤ l.toFinset.card) : ∃ w ∈ l, w ≠ a ∧ w ≠ b := by
  by_contra hc
  push_neg at hc
  have hsub : l.toFinset ⊆ {a, b} := by
    intro x hx
    rw [List.mem_toFinset] at hx
    have := hc x hx
    by_cases h1 : x = a
    · simp [h1]
    · simp [this h1]
  have h2 := Finset.card_le_card hsub
  have h3 : ({a, b} : Finset ℕ).card ≤ 2 := (Finset.card_insert_le a {b}).trans (by simp)
  omega

theorem leaf (M : List (List ℕ)) (F G S T : List ℕ) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 [])
    (h0 : 0 ∈ S) (h7 : 7 ∈ T)
    (hF : ∀ v ∈ S, F.getD v 0 ∈ S ∧ (v, F.getD v 0) ∈ E)
    (hG : ∀ v ∈ T, G.getD v 0 ∈ T ∧ (v, G.getD v 0) ∈ E)
    (hd : ∀ v ∈ S, v ∉ T) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hS : ∀ i, (fun v => F.getD v 0)^[i] 0 ∈ S := by
    intro i
    induction i with
    | zero => exact h0
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hF _ ih).1
  have hT : ∀ i, (fun v => G.getD v 0)^[i] 7 ∈ T := by
    intro i
    induction i with
    | zero => exact h7
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hG _ ih).1
  refine ⟨fun i => (fun v => F.getD v 0)^[i] 0, fun i => (fun v => G.getD v 0)^[i] 7, rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    exact ⟨hE _ (hF _ (hS i)).2, hE _ (hG _ (hT i)).2⟩
  · intro i j h
    apply hd _ (hS i)
    simp only at h
    rw [h]
    exact hT j

end PEqualNP.Outside.L_lib_28737_aux

open PEqualNP.Outside.L_lib_28737_aux in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_28737 : let N : List (List ℕ) := [[1, 5], [2, 7], [3, 9], [0, 4], [0, 10], [1, 6], [1, 2], [2, 8], [2, 3], [3, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 11 →
  (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ H
  have a0_1 : 1 ∈ M.getD 0 [] := (H 0 (by norm_num)).1 1 (by decide)
  have a0_5 : 5 ∈ M.getD 0 [] := (H 0 (by norm_num)).1 5 (by decide)
  have a1_2 : 2 ∈ M.getD 1 [] := (H 1 (by norm_num)).1 2 (by decide)
  have a1_7 : 7 ∈ M.getD 1 [] := (H 1 (by norm_num)).1 7 (by decide)
  have a2_3 : 3 ∈ M.getD 2 [] := (H 2 (by norm_num)).1 3 (by decide)
  have a2_9 : 9 ∈ M.getD 2 [] := (H 2 (by norm_num)).1 9 (by decide)
  have a3_0 : 0 ∈ M.getD 3 [] := (H 3 (by norm_num)).1 0 (by decide)
  have a3_4 : 4 ∈ M.getD 3 [] := (H 3 (by norm_num)).1 4 (by decide)
  have a4_0 : 0 ∈ M.getD 4 [] := (H 4 (by norm_num)).1 0 (by decide)
  have a4_10 : 10 ∈ M.getD 4 [] := (H 4 (by norm_num)).1 10 (by decide)
  have a5_1 : 1 ∈ M.getD 5 [] := (H 5 (by norm_num)).1 1 (by decide)
  have a5_6 : 6 ∈ M.getD 5 [] := (H 5 (by norm_num)).1 6 (by decide)
  have a6_1 : 1 ∈ M.getD 6 [] := (H 6 (by norm_num)).1 1 (by decide)
  have a6_2 : 2 ∈ M.getD 6 [] := (H 6 (by norm_num)).1 2 (by decide)
  have a7_2 : 2 ∈ M.getD 7 [] := (H 7 (by norm_num)).1 2 (by decide)
  have a7_8 : 8 ∈ M.getD 7 [] := (H 7 (by norm_num)).1 8 (by decide)
  have a8_2 : 2 ∈ M.getD 8 [] := (H 8 (by norm_num)).1 2 (by decide)
  have a8_3 : 3 ∈ M.getD 8 [] := (H 8 (by norm_num)).1 3 (by decide)
  have a9_3 : 3 ∈ M.getD 9 [] := (H 9 (by norm_num)).1 3 (by decide)
  have a9_4 : 4 ∈ M.getD 9 [] := (H 9 (by norm_num)).1 4 (by decide)
  have a10_0 : 0 ∈ M.getD 10 [] := (H 10 (by norm_num)).1 0 (by decide)
  have a10_1 : 1 ∈ M.getD 10 [] := (H 10 (by norm_num)).1 1 (by decide)
  obtain ⟨w, e3, hwa, hwb⟩ := extra _ 0 4 (H 3 (by norm_num)).2.2
  obtain ⟨hlt, hne⟩ := (H 3 (by norm_num)).2.1 w e3
  have hw : w = 1 ∨ w = 2 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 := by omega
  clear hlt hne hwa hwb
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · -- 3 -> 1
    exact leaf M [5, 0, 9, 0, 0, 6, 2, 0, 0, 4, 0] [0, 7, 0, 1, 0, 0, 0, 8, 3, 0, 0] [0, 2, 4, 5, 6, 9] [1, 3, 7, 8] [(0, 5), (1, 7), (2, 9), (3, 1), (4, 0), (5, 6), (6, 2), (7, 8), (8, 3), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 3 -> 2
    obtain ⟨w, e1, hwa, hwb⟩ := extra _ 2 7 (H 1 (by norm_num)).2.2
    obtain ⟨hlt, hne⟩ := (H 1 (by norm_num)).2.1 w e1
    have hw : w = 0 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 8 ∨ w = 9 ∨ w = 10 := by omega
    clear hlt hne hwa hwb
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · -- 1 -> 0
      exact leaf M [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 2, 0, 0, 0, 2, 0, 0, 0] [0, 1] [2, 3, 7] [(0, 1), (1, 0), (2, 3), (3, 2), (7, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 1 -> 3
      obtain ⟨w, e9, hwa, hwb⟩ := extra _ 3 4 (H 9 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (H 9 (by norm_num)).2.1 w e9
      have hw : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 10 := by omega
      clear hlt hne hwa hwb
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · -- 9 -> 0
        exact leaf M [5, 0, 9, 0, 0, 6, 2, 0, 0, 0, 0] [0, 7, 0, 4, 10, 0, 0, 8, 3, 0, 1] [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] [(0, 5), (1, 7), (2, 9), (3, 4), (4, 10), (5, 6), (6, 2), (7, 8), (8, 3), (9, 0), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 1
        obtain ⟨w, e10, hwa, hwb⟩ := extra _ 0 1 (H 10 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (H 10 (by norm_num)).2.1 w e10
        have hw : w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 := by omega
        clear hlt hne hwa hwb
        rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · -- 10 -> 2
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 10, 0, 0, 2, 0, 4, 2] [0, 1, 3] [2, 4, 7, 9, 10] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 10), (7, 2), (9, 4), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 10 -> 3
          exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 1, 0] [0, 0, 0, 4, 10, 0, 0, 8, 3, 0, 3] [0, 1, 2, 9] [3, 4, 7, 8, 10] [(0, 1), (1, 2), (2, 9), (3, 4), (4, 10), (7, 8), (8, 3), (9, 1), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 10 -> 4
          exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 1, 0] [0, 0, 0, 4, 10, 0, 0, 8, 3, 0, 4] [0, 1, 2, 9] [3, 4, 7, 8, 10] [(0, 1), (1, 2), (2, 9), (3, 4), (4, 10), (7, 8), (8, 3), (9, 1), (10, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 10 -> 5
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 10, 6, 2, 2, 0, 4, 5] [0, 1, 3] [2, 4, 5, 6, 7, 9, 10] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 10), (5, 6), (6, 2), (7, 2), (9, 4), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 10 -> 6
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 10, 0, 2, 2, 0, 4, 6] [0, 1, 3] [2, 4, 6, 7, 9, 10] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 10), (6, 2), (7, 2), (9, 4), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 10 -> 7
          exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 1, 0] [0, 0, 0, 4, 10, 0, 0, 8, 3, 0, 7] [0, 1, 2, 9] [3, 4, 7, 8, 10] [(0, 1), (1, 2), (2, 9), (3, 4), (4, 10), (7, 8), (8, 3), (9, 1), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 10 -> 8
          exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 1, 0] [0, 0, 0, 4, 10, 0, 0, 8, 3, 0, 8] [0, 1, 2, 9] [3, 4, 7, 8, 10] [(0, 1), (1, 2), (2, 9), (3, 4), (4, 10), (7, 8), (8, 3), (9, 1), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 10 -> 9
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 10, 0, 0, 2, 0, 4, 9] [0, 1, 3] [2, 4, 7, 9, 10] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 10), (7, 2), (9, 4), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 2
        exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 0, 0, 0, 2, 0, 2, 0] [0, 1, 3] [2, 7, 9] [(0, 1), (1, 3), (2, 9), (3, 0), (7, 2), (9, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 5
        exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 0, 6, 2, 2, 0, 5, 0] [0, 1, 3] [2, 5, 6, 7, 9] [(0, 1), (1, 3), (2, 9), (3, 0), (5, 6), (6, 2), (7, 2), (9, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 6
        exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 0, 0, 2, 2, 0, 6, 0] [0, 1, 3] [2, 6, 7, 9] [(0, 1), (1, 3), (2, 9), (3, 0), (6, 2), (7, 2), (9, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 7
        exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 0, 0, 0, 2, 0, 7, 0] [0, 1, 3] [2, 7, 9] [(0, 1), (1, 3), (2, 9), (3, 0), (7, 2), (9, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 8
        exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 0, 0, 0, 2, 2, 8, 0] [0, 1, 3] [2, 7, 8, 9] [(0, 1), (1, 3), (2, 9), (3, 0), (7, 2), (8, 2), (9, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 10
        obtain ⟨w, e4, hwa, hwb⟩ := extra _ 0 10 (H 4 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (H 4 (by norm_num)).2.1 w e4
        have hw : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 := by omega
        clear hlt hne hwa hwb
        rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · -- 4 -> 1
          exact leaf M [5, 0, 9, 0, 0, 6, 2, 0, 0, 10, 0] [0, 7, 0, 4, 1, 0, 0, 8, 3, 0, 0] [0, 2, 5, 6, 9, 10] [1, 3, 4, 7, 8] [(0, 5), (1, 7), (2, 9), (3, 4), (4, 1), (5, 6), (6, 2), (7, 8), (8, 3), (9, 10), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 2
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 2, 0, 0, 2, 0, 4, 0] [0, 1, 3] [2, 4, 7, 9] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 2), (7, 2), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 3
          exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 10, 0] [0, 0, 0, 4, 3, 0, 0, 8, 3, 0, 0] [0, 1, 2, 9, 10] [3, 4, 7, 8] [(0, 1), (1, 2), (2, 9), (3, 4), (4, 3), (7, 8), (8, 3), (9, 10), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 5
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 5, 6, 2, 2, 0, 4, 0] [0, 1, 3] [2, 4, 5, 6, 7, 9] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 5), (5, 6), (6, 2), (7, 2), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 6
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 6, 0, 2, 2, 0, 4, 0] [0, 1, 3] [2, 4, 6, 7, 9] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 6), (6, 2), (7, 2), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 7
          exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 10, 0] [0, 0, 0, 4, 7, 0, 0, 8, 3, 0, 0] [0, 1, 2, 9, 10] [3, 4, 7, 8] [(0, 1), (1, 2), (2, 9), (3, 4), (4, 7), (7, 8), (8, 3), (9, 10), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 8
          exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 10, 0] [0, 0, 0, 4, 8, 0, 0, 8, 3, 0, 0] [0, 1, 2, 9, 10] [3, 4, 7, 8] [(0, 1), (1, 2), (2, 9), (3, 4), (4, 8), (7, 8), (8, 3), (9, 10), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 9
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 9, 0, 0, 2, 0, 4, 0] [0, 1, 3] [2, 4, 7, 9] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 9), (7, 2), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 1 -> 4
      exact leaf M [1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 2, 0, 0, 0, 2, 0, 0, 0] [0, 1, 4] [2, 3, 7] [(0, 1), (1, 4), (2, 3), (3, 2), (4, 0), (7, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 1 -> 5
      exact leaf M [1, 5, 0, 0, 0, 1, 0, 0, 0, 0, 0] [0, 0, 3, 2, 0, 0, 0, 2, 0, 0, 0] [0, 1, 5] [2, 3, 7] [(0, 1), (1, 5), (2, 3), (3, 2), (5, 1), (7, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 1 -> 6
      exact leaf M [1, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0] [0, 0, 3, 2, 0, 0, 0, 2, 0, 0, 0] [0, 1, 6] [2, 3, 7] [(0, 1), (1, 6), (2, 3), (3, 2), (6, 1), (7, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 1 -> 8
      obtain ⟨w, e8, hwa, hwb⟩ := extra _ 2 3 (H 8 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (H 8 (by norm_num)).2.1 w e8
      have hw : w = 0 ∨ w = 1 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 9 ∨ w = 10 := by omega
      clear hlt hne hwa hwb
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · -- 8 -> 0
        exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 2, 0, 0, 0, 2, 0, 0, 0] [0, 1, 8] [2, 3, 7] [(0, 1), (1, 8), (2, 3), (3, 2), (7, 2), (8, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 8 -> 1
        exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0] [0, 0, 3, 2, 0, 0, 0, 2, 0, 0, 0] [0, 1, 8] [2, 3, 7] [(0, 1), (1, 8), (2, 3), (3, 2), (7, 2), (8, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 8 -> 4
        exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 4, 0, 0] [0, 0, 3, 2, 0, 0, 0, 2, 0, 0, 0] [0, 1, 4, 8] [2, 3, 7] [(0, 1), (1, 8), (2, 3), (3, 2), (4, 0), (7, 2), (8, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 8 -> 5
        exact leaf M [1, 8, 0, 0, 0, 1, 0, 0, 5, 0, 0] [0, 0, 3, 2, 0, 0, 0, 2, 0, 0, 0] [0, 1, 5, 8] [2, 3, 7] [(0, 1), (1, 8), (2, 3), (3, 2), (5, 1), (7, 2), (8, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 8 -> 6
        exact leaf M [1, 8, 0, 0, 0, 0, 1, 0, 6, 0, 0] [0, 0, 3, 2, 0, 0, 0, 2, 0, 0, 0] [0, 1, 6, 8] [2, 3, 7] [(0, 1), (1, 8), (2, 3), (3, 2), (6, 1), (7, 2), (8, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 8 -> 7
        exact leaf M [1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 8, 7, 0, 0] [0, 1, 2, 3] [7, 8] [(0, 1), (1, 2), (2, 3), (3, 0), (7, 8), (8, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 8 -> 9
        exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 9, 4, 0] [0, 0, 3, 2, 0, 0, 0, 2, 0, 0, 0] [0, 1, 4, 8, 9] [2, 3, 7] [(0, 1), (1, 8), (2, 3), (3, 2), (4, 0), (7, 2), (8, 9), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 8 -> 10
        exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 10, 0, 0] [0, 0, 3, 2, 0, 0, 0, 2, 0, 0, 0] [0, 1, 8, 10] [2, 3, 7] [(0, 1), (1, 8), (2, 3), (3, 2), (7, 2), (8, 10), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 1 -> 9
      exact leaf M [1, 9, 0, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 3, 2, 0, 0, 0, 2, 0, 0, 0] [0, 1, 4, 9] [2, 3, 7] [(0, 1), (1, 9), (2, 3), (3, 2), (4, 0), (7, 2), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 1 -> 10
      exact leaf M [1, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 2, 0, 0, 0, 2, 0, 0, 0] [0, 1, 10] [2, 3, 7] [(0, 1), (1, 10), (2, 3), (3, 2), (7, 2), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 3 -> 5
    obtain ⟨w, e6, hwa, hwb⟩ := extra _ 1 2 (H 6 (by norm_num)).2.2
    obtain ⟨hlt, hne⟩ := (H 6 (by norm_num)).2.1 w e6
    have hw : w = 0 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 := by omega
    clear hlt hne hwa hwb
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · -- 6 -> 0
      exact leaf M [5, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 2, 3, 4, 10, 0, 0, 2, 0, 0, 1] [0, 5, 6] [1, 2, 3, 4, 7, 10] [(0, 5), (1, 2), (2, 3), (3, 4), (4, 10), (5, 6), (6, 0), (7, 2), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 6 -> 3
      exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 5, 0, 6, 3, 8, 3, 0, 0] [0, 1, 2, 4, 9] [3, 5, 6, 7, 8] [(0, 1), (1, 2), (2, 9), (3, 5), (4, 0), (5, 6), (6, 3), (7, 8), (8, 3), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 6 -> 4
      obtain ⟨w, e9, hwa, hwb⟩ := extra _ 3 4 (H 9 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (H 9 (by norm_num)).2.1 w e9
      have hw : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 10 := by omega
      clear hlt hne hwa hwb
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · -- 9 -> 0
        exact leaf M [5, 0, 9, 0, 0, 6, 2, 0, 0, 0, 0] [0, 7, 0, 4, 10, 0, 0, 8, 3, 0, 1] [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] [(0, 5), (1, 7), (2, 9), (3, 4), (4, 10), (5, 6), (6, 2), (7, 8), (8, 3), (9, 0), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 1
        exact leaf M [5, 0, 0, 0, 0, 6, 4, 0, 0, 0, 0] [0, 2, 9, 0, 0, 0, 0, 2, 0, 1, 0] [0, 4, 5, 6] [1, 2, 7, 9] [(0, 5), (1, 2), (2, 9), (4, 0), (5, 6), (6, 4), (7, 2), (9, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 2
        exact leaf M [5, 0, 9, 0, 0, 6, 2, 0, 0, 2, 0] [0, 7, 0, 4, 10, 0, 0, 8, 3, 0, 1] [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] [(0, 5), (1, 7), (2, 9), (3, 4), (4, 10), (5, 6), (6, 2), (7, 8), (8, 3), (9, 2), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 5
        exact leaf M [5, 0, 9, 0, 0, 6, 2, 0, 0, 5, 0] [0, 7, 0, 4, 10, 0, 0, 8, 3, 0, 1] [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] [(0, 5), (1, 7), (2, 9), (3, 4), (4, 10), (5, 6), (6, 2), (7, 8), (8, 3), (9, 5), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 6
        exact leaf M [5, 0, 9, 0, 0, 6, 2, 0, 0, 6, 0] [0, 7, 0, 4, 10, 0, 0, 8, 3, 0, 1] [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] [(0, 5), (1, 7), (2, 9), (3, 4), (4, 10), (5, 6), (6, 2), (7, 8), (8, 3), (9, 6), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 7
        exact leaf M [5, 0, 0, 0, 0, 6, 4, 0, 0, 0, 0] [0, 0, 9, 0, 0, 0, 0, 2, 0, 7, 0] [0, 4, 5, 6] [2, 7, 9] [(0, 5), (2, 9), (4, 0), (5, 6), (6, 4), (7, 2), (9, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 8
        exact leaf M [5, 0, 0, 0, 0, 6, 4, 0, 0, 0, 0] [0, 0, 9, 0, 0, 0, 0, 2, 2, 8, 0] [0, 4, 5, 6] [2, 7, 8, 9] [(0, 5), (2, 9), (4, 0), (5, 6), (6, 4), (7, 2), (8, 2), (9, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 10
        exact leaf M [5, 0, 0, 0, 0, 6, 4, 0, 0, 0, 0] [0, 2, 9, 0, 0, 0, 0, 2, 0, 10, 1] [0, 4, 5, 6] [1, 2, 7, 9, 10] [(0, 5), (1, 2), (2, 9), (4, 0), (5, 6), (6, 4), (7, 2), (9, 10), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 6 -> 5
      exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 5, 0, 6, 5, 8, 3, 0, 0] [0, 1, 2, 4, 9] [3, 5, 6, 7, 8] [(0, 1), (1, 2), (2, 9), (3, 5), (4, 0), (5, 6), (6, 5), (7, 8), (8, 3), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 6 -> 7
      exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 5, 0, 6, 7, 8, 3, 0, 0] [0, 1, 2, 4, 9] [3, 5, 6, 7, 8] [(0, 1), (1, 2), (2, 9), (3, 5), (4, 0), (5, 6), (6, 7), (7, 8), (8, 3), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 6 -> 8
      exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 5, 0, 6, 8, 8, 3, 0, 0] [0, 1, 2, 4, 9] [3, 5, 6, 7, 8] [(0, 1), (1, 2), (2, 9), (3, 5), (4, 0), (5, 6), (6, 8), (7, 8), (8, 3), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 6 -> 9
      obtain ⟨w, e2, hwa, hwb⟩ := extra _ 3 9 (H 2 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (H 2 (by norm_num)).2.1 w e2
      have hw : w = 0 ∨ w = 1 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 10 := by omega
      clear hlt hne hwa hwb
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · -- 2 -> 0
        exact leaf M [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 5, 0, 6, 9, 8, 3, 3, 0] [0, 1, 2] [3, 5, 6, 7, 8, 9] [(0, 1), (1, 2), (2, 0), (3, 5), (5, 6), (6, 9), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 1
        exact leaf M [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 5, 0, 6, 9, 8, 3, 3, 0] [0, 1, 2] [3, 5, 6, 7, 8, 9] [(0, 1), (1, 2), (2, 1), (3, 5), (5, 6), (6, 9), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 4
        exact leaf M [1, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 5, 0, 6, 9, 8, 3, 3, 0] [0, 1, 2, 4] [3, 5, 6, 7, 8, 9] [(0, 1), (1, 2), (2, 4), (3, 5), (4, 0), (5, 6), (6, 9), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 5
        exact leaf M [5, 0, 5, 0, 0, 6, 2, 0, 0, 0, 0] [0, 7, 0, 4, 10, 0, 0, 8, 3, 0, 1] [0, 2, 5, 6] [1, 3, 4, 7, 8, 10] [(0, 5), (1, 7), (2, 5), (3, 4), (4, 10), (5, 6), (6, 2), (7, 8), (8, 3), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 6
        exact leaf M [5, 0, 6, 0, 0, 6, 2, 0, 0, 0, 0] [0, 7, 0, 4, 10, 0, 0, 8, 3, 0, 1] [0, 2, 5, 6] [1, 3, 4, 7, 8, 10] [(0, 5), (1, 7), (2, 6), (3, 4), (4, 10), (5, 6), (6, 2), (7, 8), (8, 3), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 7
        exact leaf M [5, 0, 0, 0, 0, 6, 9, 0, 0, 3, 0] [0, 0, 7, 0, 0, 0, 0, 2, 0, 0, 0] [0, 3, 5, 6, 9] [2, 7] [(0, 5), (2, 7), (3, 0), (5, 6), (6, 9), (7, 2), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 8
        exact leaf M [5, 0, 0, 0, 0, 6, 9, 0, 0, 3, 0] [0, 0, 8, 0, 0, 0, 0, 2, 2, 0, 0] [0, 3, 5, 6, 9] [2, 7, 8] [(0, 5), (2, 8), (3, 0), (5, 6), (6, 9), (7, 2), (8, 2), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 10
        exact leaf M [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 5, 0, 6, 9, 8, 3, 3, 0] [0, 1, 2, 10] [3, 5, 6, 7, 8, 9] [(0, 1), (1, 2), (2, 10), (3, 5), (5, 6), (6, 9), (7, 8), (8, 3), (9, 3), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 6 -> 10
      obtain ⟨w, e10, hwa, hwb⟩ := extra _ 0 1 (H 10 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (H 10 (by norm_num)).2.1 w e10
      have hw : w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 := by omega
      clear hlt hne hwa hwb
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · -- 10 -> 2
        obtain ⟨w, e1, hwa, hwb⟩ := extra _ 2 7 (H 1 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (H 1 (by norm_num)).2.1 w e1
        have hw : w = 0 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 8 ∨ w = 9 ∨ w = 10 := by omega
        clear hlt hne hwa hwb
        rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · -- 1 -> 0
          exact leaf M [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 0, 2, 0, 0, 2] [0, 1] [2, 3, 4, 7, 10] [(0, 1), (1, 0), (2, 3), (3, 4), (4, 10), (7, 2), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 3
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 10, 0, 0, 2, 0, 4, 2] [0, 1, 3] [2, 4, 7, 9, 10] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 10), (7, 2), (9, 4), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 4
          exact leaf M [1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 5, 0, 6, 2, 2, 0, 0, 0] [0, 1, 4] [2, 3, 5, 6, 7] [(0, 1), (1, 4), (2, 3), (3, 5), (4, 0), (5, 6), (6, 2), (7, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 5
          exact leaf M [1, 5, 0, 0, 0, 1, 0, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 0, 2, 0, 0, 2] [0, 1, 5] [2, 3, 4, 7, 10] [(0, 1), (1, 5), (2, 3), (3, 4), (4, 10), (5, 1), (7, 2), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 6
          exact leaf M [1, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 0, 2, 0, 0, 2] [0, 1, 6] [2, 3, 4, 7, 10] [(0, 1), (1, 6), (2, 3), (3, 4), (4, 10), (6, 1), (7, 2), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 8
          exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 3, 0, 0] [0, 0, 9, 0, 10, 0, 0, 2, 0, 4, 2] [0, 1, 3, 8] [2, 4, 7, 9, 10] [(0, 1), (1, 8), (2, 9), (3, 0), (4, 10), (7, 2), (8, 3), (9, 4), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 9
          exact leaf M [1, 9, 0, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 3, 5, 0, 6, 2, 2, 0, 0, 0] [0, 1, 4, 9] [2, 3, 5, 6, 7] [(0, 1), (1, 9), (2, 3), (3, 5), (4, 0), (5, 6), (6, 2), (7, 2), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 10
          exact leaf M [1, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 5, 0, 6, 2, 2, 0, 0, 0] [0, 1, 10] [2, 3, 5, 6, 7] [(0, 1), (1, 10), (2, 3), (3, 5), (5, 6), (6, 2), (7, 2), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 10 -> 3
        exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 5, 0, 6, 10, 8, 3, 0, 3] [0, 1, 2, 4, 9] [3, 5, 6, 7, 8, 10] [(0, 1), (1, 2), (2, 9), (3, 5), (4, 0), (5, 6), (6, 10), (7, 8), (8, 3), (9, 4), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 10 -> 4
        obtain ⟨w, e1, hwa, hwb⟩ := extra _ 2 7 (H 1 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (H 1 (by norm_num)).2.1 w e1
        have hw : w = 0 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 8 ∨ w = 9 ∨ w = 10 := by omega
        clear hlt hne hwa hwb
        rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · -- 1 -> 0
          exact leaf M [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 0, 2, 0, 0, 4] [0, 1] [2, 3, 4, 7, 10] [(0, 1), (1, 0), (2, 3), (3, 4), (4, 10), (7, 2), (10, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 3
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 10, 0, 0, 2, 0, 4, 4] [0, 1, 3] [2, 4, 7, 9, 10] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 10), (7, 2), (9, 4), (10, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 4
          exact leaf M [1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 5, 0, 6, 2, 2, 0, 0, 0] [0, 1, 4] [2, 3, 5, 6, 7] [(0, 1), (1, 4), (2, 3), (3, 5), (4, 0), (5, 6), (6, 2), (7, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 5
          exact leaf M [1, 5, 0, 0, 0, 1, 0, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 0, 2, 0, 0, 4] [0, 1, 5] [2, 3, 4, 7, 10] [(0, 1), (1, 5), (2, 3), (3, 4), (4, 10), (5, 1), (7, 2), (10, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 6
          exact leaf M [1, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 0, 2, 0, 0, 4] [0, 1, 6] [2, 3, 4, 7, 10] [(0, 1), (1, 6), (2, 3), (3, 4), (4, 10), (6, 1), (7, 2), (10, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 8
          exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 3, 0, 0] [0, 0, 9, 0, 10, 0, 0, 2, 0, 4, 4] [0, 1, 3, 8] [2, 4, 7, 9, 10] [(0, 1), (1, 8), (2, 9), (3, 0), (4, 10), (7, 2), (8, 3), (9, 4), (10, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 9
          exact leaf M [1, 9, 0, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 3, 5, 0, 6, 2, 2, 0, 0, 0] [0, 1, 4, 9] [2, 3, 5, 6, 7] [(0, 1), (1, 9), (2, 3), (3, 5), (4, 0), (5, 6), (6, 2), (7, 2), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 10
          exact leaf M [1, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 5, 0, 6, 2, 2, 0, 0, 0] [0, 1, 10] [2, 3, 5, 6, 7] [(0, 1), (1, 10), (2, 3), (3, 5), (5, 6), (6, 2), (7, 2), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 10 -> 5
        exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 5, 0, 6, 10, 8, 3, 0, 5] [0, 1, 2, 4, 9] [3, 5, 6, 7, 8, 10] [(0, 1), (1, 2), (2, 9), (3, 5), (4, 0), (5, 6), (6, 10), (7, 8), (8, 3), (9, 4), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 10 -> 6
        exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 5, 0, 6, 10, 8, 3, 0, 6] [0, 1, 2, 4, 9] [3, 5, 6, 7, 8, 10] [(0, 1), (1, 2), (2, 9), (3, 5), (4, 0), (5, 6), (6, 10), (7, 8), (8, 3), (9, 4), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 10 -> 7
        exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 5, 0, 6, 10, 8, 3, 0, 7] [0, 1, 2, 4, 9] [3, 5, 6, 7, 8, 10] [(0, 1), (1, 2), (2, 9), (3, 5), (4, 0), (5, 6), (6, 10), (7, 8), (8, 3), (9, 4), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 10 -> 8
        exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 5, 0, 6, 10, 8, 3, 0, 8] [0, 1, 2, 4, 9] [3, 5, 6, 7, 8, 10] [(0, 1), (1, 2), (2, 9), (3, 5), (4, 0), (5, 6), (6, 10), (7, 8), (8, 3), (9, 4), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 10 -> 9
        obtain ⟨w, e1, hwa, hwb⟩ := extra _ 2 7 (H 1 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (H 1 (by norm_num)).2.1 w e1
        have hw : w = 0 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 8 ∨ w = 9 ∨ w = 10 := by omega
        clear hlt hne hwa hwb
        rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · -- 1 -> 0
          exact leaf M [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 0, 2, 0, 3, 9] [0, 1] [2, 3, 4, 7, 9, 10] [(0, 1), (1, 0), (2, 3), (3, 4), (4, 10), (7, 2), (9, 3), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 3
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 10, 0, 0, 2, 0, 4, 9] [0, 1, 3] [2, 4, 7, 9, 10] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 10), (7, 2), (9, 4), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 4
          exact leaf M [1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 5, 0, 6, 2, 2, 0, 0, 0] [0, 1, 4] [2, 3, 5, 6, 7] [(0, 1), (1, 4), (2, 3), (3, 5), (4, 0), (5, 6), (6, 2), (7, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 5
          exact leaf M [1, 5, 0, 0, 0, 1, 0, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 0, 2, 0, 3, 9] [0, 1, 5] [2, 3, 4, 7, 9, 10] [(0, 1), (1, 5), (2, 3), (3, 4), (4, 10), (5, 1), (7, 2), (9, 3), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 6
          exact leaf M [1, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 0, 2, 0, 3, 9] [0, 1, 6] [2, 3, 4, 7, 9, 10] [(0, 1), (1, 6), (2, 3), (3, 4), (4, 10), (6, 1), (7, 2), (9, 3), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 8
          exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 3, 0, 0] [0, 0, 9, 0, 10, 0, 0, 2, 0, 4, 9] [0, 1, 3, 8] [2, 4, 7, 9, 10] [(0, 1), (1, 8), (2, 9), (3, 0), (4, 10), (7, 2), (8, 3), (9, 4), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 9
          exact leaf M [1, 9, 0, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 3, 5, 0, 6, 2, 2, 0, 0, 0] [0, 1, 4, 9] [2, 3, 5, 6, 7] [(0, 1), (1, 9), (2, 3), (3, 5), (4, 0), (5, 6), (6, 2), (7, 2), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 1 -> 10
          exact leaf M [1, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 5, 0, 6, 2, 2, 0, 0, 0] [0, 1, 10] [2, 3, 5, 6, 7] [(0, 1), (1, 10), (2, 3), (3, 5), (5, 6), (6, 2), (7, 2), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 3 -> 6
    obtain ⟨w, e6, hwa, hwb⟩ := extra _ 1 2 (H 6 (by norm_num)).2.2
    obtain ⟨hlt, hne⟩ := (H 6 (by norm_num)).2.1 w e6
    have hw : w = 0 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 := by omega
    clear hlt hne hwa hwb
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · -- 6 -> 0
      exact leaf M [5, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0] [0, 2, 3, 4, 10, 0, 0, 2, 0, 0, 1] [0, 5, 6] [1, 2, 3, 4, 7, 10] [(0, 5), (1, 2), (2, 3), (3, 4), (4, 10), (5, 6), (6, 0), (7, 2), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 6 -> 3
      exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 6, 0, 0, 3, 8, 3, 0, 0] [0, 1, 2, 4, 9] [3, 6, 7, 8] [(0, 1), (1, 2), (2, 9), (3, 6), (4, 0), (6, 3), (7, 8), (8, 3), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 6 -> 4
      obtain ⟨w, e9, hwa, hwb⟩ := extra _ 3 4 (H 9 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (H 9 (by norm_num)).2.1 w e9
      have hw : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 10 := by omega
      clear hlt hne hwa hwb
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · -- 9 -> 0
        exact leaf M [5, 0, 9, 0, 0, 6, 2, 0, 0, 0, 0] [0, 7, 0, 4, 10, 0, 0, 8, 3, 0, 1] [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] [(0, 5), (1, 7), (2, 9), (3, 4), (4, 10), (5, 6), (6, 2), (7, 8), (8, 3), (9, 0), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 1
        exact leaf M [5, 0, 0, 0, 0, 6, 4, 0, 0, 0, 0] [0, 2, 9, 0, 0, 0, 0, 2, 0, 1, 0] [0, 4, 5, 6] [1, 2, 7, 9] [(0, 5), (1, 2), (2, 9), (4, 0), (5, 6), (6, 4), (7, 2), (9, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 2
        exact leaf M [5, 0, 9, 0, 0, 6, 2, 0, 0, 2, 0] [0, 7, 0, 4, 10, 0, 0, 8, 3, 0, 1] [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] [(0, 5), (1, 7), (2, 9), (3, 4), (4, 10), (5, 6), (6, 2), (7, 8), (8, 3), (9, 2), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 5
        exact leaf M [5, 0, 9, 0, 0, 6, 2, 0, 0, 5, 0] [0, 7, 0, 4, 10, 0, 0, 8, 3, 0, 1] [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] [(0, 5), (1, 7), (2, 9), (3, 4), (4, 10), (5, 6), (6, 2), (7, 8), (8, 3), (9, 5), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 6
        exact leaf M [5, 0, 9, 0, 0, 6, 2, 0, 0, 6, 0] [0, 7, 0, 4, 10, 0, 0, 8, 3, 0, 1] [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] [(0, 5), (1, 7), (2, 9), (3, 4), (4, 10), (5, 6), (6, 2), (7, 8), (8, 3), (9, 6), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 7
        exact leaf M [5, 0, 0, 0, 0, 6, 4, 0, 0, 0, 0] [0, 0, 9, 0, 0, 0, 0, 2, 0, 7, 0] [0, 4, 5, 6] [2, 7, 9] [(0, 5), (2, 9), (4, 0), (5, 6), (6, 4), (7, 2), (9, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 8
        exact leaf M [5, 0, 0, 0, 0, 6, 4, 0, 0, 0, 0] [0, 0, 9, 0, 0, 0, 0, 2, 2, 8, 0] [0, 4, 5, 6] [2, 7, 8, 9] [(0, 5), (2, 9), (4, 0), (5, 6), (6, 4), (7, 2), (8, 2), (9, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 9 -> 10
        exact leaf M [5, 0, 0, 0, 0, 6, 4, 0, 0, 0, 0] [0, 2, 9, 0, 0, 0, 0, 2, 0, 10, 1] [0, 4, 5, 6] [1, 2, 7, 9, 10] [(0, 5), (1, 2), (2, 9), (4, 0), (5, 6), (6, 4), (7, 2), (9, 10), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 6 -> 5
      exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 6, 0, 6, 5, 8, 3, 0, 0] [0, 1, 2, 4, 9] [3, 5, 6, 7, 8] [(0, 1), (1, 2), (2, 9), (3, 6), (4, 0), (5, 6), (6, 5), (7, 8), (8, 3), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 6 -> 7
      exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 6, 0, 0, 7, 8, 3, 0, 0] [0, 1, 2, 4, 9] [3, 6, 7, 8] [(0, 1), (1, 2), (2, 9), (3, 6), (4, 0), (6, 7), (7, 8), (8, 3), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 6 -> 8
      exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 6, 0, 0, 8, 8, 3, 0, 0] [0, 1, 2, 4, 9] [3, 6, 7, 8] [(0, 1), (1, 2), (2, 9), (3, 6), (4, 0), (6, 8), (7, 8), (8, 3), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 6 -> 9
      obtain ⟨w, e2, hwa, hwb⟩ := extra _ 3 9 (H 2 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (H 2 (by norm_num)).2.1 w e2
      have hw : w = 0 ∨ w = 1 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 10 := by omega
      clear hlt hne hwa hwb
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · -- 2 -> 0
        exact leaf M [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 6, 0, 0, 9, 8, 3, 3, 0] [0, 1, 2] [3, 6, 7, 8, 9] [(0, 1), (1, 2), (2, 0), (3, 6), (6, 9), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 1
        exact leaf M [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 6, 0, 0, 9, 8, 3, 3, 0] [0, 1, 2] [3, 6, 7, 8, 9] [(0, 1), (1, 2), (2, 1), (3, 6), (6, 9), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 4
        exact leaf M [1, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 6, 0, 0, 9, 8, 3, 3, 0] [0, 1, 2, 4] [3, 6, 7, 8, 9] [(0, 1), (1, 2), (2, 4), (3, 6), (4, 0), (6, 9), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 5
        exact leaf M [1, 2, 5, 0, 0, 1, 0, 0, 0, 0, 0] [0, 0, 0, 6, 0, 0, 9, 8, 3, 3, 0] [0, 1, 2, 5] [3, 6, 7, 8, 9] [(0, 1), (1, 2), (2, 5), (3, 6), (5, 1), (6, 9), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 6
        exact leaf M [5, 0, 6, 0, 0, 6, 2, 0, 0, 0, 0] [0, 7, 0, 4, 10, 0, 0, 8, 3, 0, 1] [0, 2, 5, 6] [1, 3, 4, 7, 8, 10] [(0, 5), (1, 7), (2, 6), (3, 4), (4, 10), (5, 6), (6, 2), (7, 8), (8, 3), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 7
        exact leaf M [5, 0, 0, 0, 0, 6, 9, 0, 0, 3, 0] [0, 0, 7, 0, 0, 0, 0, 2, 0, 0, 0] [0, 3, 5, 6, 9] [2, 7] [(0, 5), (2, 7), (3, 0), (5, 6), (6, 9), (7, 2), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 8
        exact leaf M [5, 0, 0, 0, 0, 6, 9, 0, 0, 3, 0] [0, 0, 8, 0, 0, 0, 0, 2, 2, 0, 0] [0, 3, 5, 6, 9] [2, 7, 8] [(0, 5), (2, 8), (3, 0), (5, 6), (6, 9), (7, 2), (8, 2), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 10
        exact leaf M [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 6, 0, 0, 9, 8, 3, 3, 0] [0, 1, 2, 10] [3, 6, 7, 8, 9] [(0, 1), (1, 2), (2, 10), (3, 6), (6, 9), (7, 8), (8, 3), (9, 3), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 6 -> 10
      obtain ⟨w, e1, hwa, hwb⟩ := extra _ 2 7 (H 1 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (H 1 (by norm_num)).2.1 w e1
      have hw : w = 0 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 8 ∨ w = 9 ∨ w = 10 := by omega
      clear hlt hne hwa hwb
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · -- 1 -> 0
        exact leaf M [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 6, 0, 0, 2, 2, 0, 0, 0] [0, 1] [2, 3, 6, 7] [(0, 1), (1, 0), (2, 3), (3, 6), (6, 2), (7, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 1 -> 3
        obtain ⟨w, e4, hwa, hwb⟩ := extra _ 0 10 (H 4 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (H 4 (by norm_num)).2.1 w e4
        have hw : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 := by omega
        clear hlt hne hwa hwb
        rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · -- 4 -> 1
          exact leaf M [5, 0, 0, 0, 0, 6, 10, 0, 0, 0, 0] [0, 2, 3, 4, 1, 0, 0, 2, 0, 0, 0] [0, 5, 6, 10] [1, 2, 3, 4, 7] [(0, 5), (1, 2), (2, 3), (3, 4), (4, 1), (5, 6), (6, 10), (7, 2), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 2
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 2, 0, 0, 2, 0, 4, 0] [0, 1, 3] [2, 4, 7, 9] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 2), (7, 2), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 3
          exact leaf M [5, 0, 0, 0, 0, 6, 10, 0, 0, 0, 0] [0, 0, 3, 4, 3, 0, 0, 2, 0, 0, 0] [0, 5, 6, 10] [2, 3, 4, 7] [(0, 5), (2, 3), (3, 4), (4, 3), (5, 6), (6, 10), (7, 2), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 5
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 5, 6, 2, 2, 0, 4, 0] [0, 1, 3] [2, 4, 5, 6, 7, 9] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 5), (5, 6), (6, 2), (7, 2), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 6
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 6, 0, 2, 2, 0, 4, 0] [0, 1, 3] [2, 4, 6, 7, 9] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 6), (6, 2), (7, 2), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 7
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 7, 0, 0, 2, 0, 4, 0] [0, 1, 3] [2, 4, 7, 9] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 7), (7, 2), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 8
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 8, 0, 0, 2, 2, 4, 0] [0, 1, 3] [2, 4, 7, 8, 9] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 8), (7, 2), (8, 2), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 9
          exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 9, 0, 0, 2, 0, 4, 0] [0, 1, 3] [2, 4, 7, 9] [(0, 1), (1, 3), (2, 9), (3, 0), (4, 9), (7, 2), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 1 -> 4
        exact leaf M [1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 6, 0, 0, 2, 2, 0, 0, 0] [0, 1, 4] [2, 3, 6, 7] [(0, 1), (1, 4), (2, 3), (3, 6), (4, 0), (6, 2), (7, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 1 -> 5
        exact leaf M [1, 5, 0, 0, 0, 1, 0, 0, 0, 0, 0] [0, 0, 3, 6, 0, 0, 2, 2, 0, 0, 0] [0, 1, 5] [2, 3, 6, 7] [(0, 1), (1, 5), (2, 3), (3, 6), (5, 1), (6, 2), (7, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 1 -> 6
        obtain ⟨w, e10, hwa, hwb⟩ := extra _ 0 1 (H 10 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (H 10 (by norm_num)).2.1 w e10
        have hw : w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 := by omega
        clear hlt hne hwa hwb
        rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · -- 10 -> 2
          exact leaf M [1, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 0, 2, 0, 0, 2] [0, 1, 6] [2, 3, 4, 7, 10] [(0, 1), (1, 6), (2, 3), (3, 4), (4, 10), (6, 1), (7, 2), (10, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 10 -> 3
          exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 6, 0, 0, 10, 8, 3, 0, 3] [0, 1, 2, 4, 9] [3, 6, 7, 8, 10] [(0, 1), (1, 2), (2, 9), (3, 6), (4, 0), (6, 10), (7, 8), (8, 3), (9, 4), (10, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 10 -> 4
          exact leaf M [1, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 0, 2, 0, 0, 4] [0, 1, 6] [2, 3, 4, 7, 10] [(0, 1), (1, 6), (2, 3), (3, 4), (4, 10), (6, 1), (7, 2), (10, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 10 -> 5
          exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 6, 0, 6, 10, 8, 3, 0, 5] [0, 1, 2, 4, 9] [3, 5, 6, 7, 8, 10] [(0, 1), (1, 2), (2, 9), (3, 6), (4, 0), (5, 6), (6, 10), (7, 8), (8, 3), (9, 4), (10, 5)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 10 -> 6
          exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 6, 0, 0, 10, 8, 3, 0, 6] [0, 1, 2, 4, 9] [3, 6, 7, 8, 10] [(0, 1), (1, 2), (2, 9), (3, 6), (4, 0), (6, 10), (7, 8), (8, 3), (9, 4), (10, 6)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 10 -> 7
          exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 6, 0, 0, 10, 8, 3, 0, 7] [0, 1, 2, 4, 9] [3, 6, 7, 8, 10] [(0, 1), (1, 2), (2, 9), (3, 6), (4, 0), (6, 10), (7, 8), (8, 3), (9, 4), (10, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 10 -> 8
          exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 6, 0, 0, 10, 8, 3, 0, 8] [0, 1, 2, 4, 9] [3, 6, 7, 8, 10] [(0, 1), (1, 2), (2, 9), (3, 6), (4, 0), (6, 10), (7, 8), (8, 3), (9, 4), (10, 8)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 10 -> 9
          exact leaf M [1, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0] [0, 0, 3, 4, 10, 0, 0, 2, 0, 3, 9] [0, 1, 6] [2, 3, 4, 7, 9, 10] [(0, 1), (1, 6), (2, 3), (3, 4), (4, 10), (6, 1), (7, 2), (9, 3), (10, 9)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 1 -> 8
        obtain ⟨w, e4, hwa, hwb⟩ := extra _ 0 10 (H 4 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (H 4 (by norm_num)).2.1 w e4
        have hw : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 := by omega
        clear hlt hne hwa hwb
        rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · -- 4 -> 1
          exact leaf M [5, 0, 0, 0, 0, 6, 10, 0, 0, 0, 0] [0, 2, 3, 4, 1, 0, 0, 2, 0, 0, 0] [0, 5, 6, 10] [1, 2, 3, 4, 7] [(0, 5), (1, 2), (2, 3), (3, 4), (4, 1), (5, 6), (6, 10), (7, 2), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 2
          exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 3, 0, 0] [0, 0, 9, 0, 2, 0, 0, 2, 0, 4, 0] [0, 1, 3, 8] [2, 4, 7, 9] [(0, 1), (1, 8), (2, 9), (3, 0), (4, 2), (7, 2), (8, 3), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 3
          exact leaf M [5, 0, 0, 0, 0, 6, 10, 0, 0, 0, 0] [0, 0, 3, 4, 3, 0, 0, 2, 0, 0, 0] [0, 5, 6, 10] [2, 3, 4, 7] [(0, 5), (2, 3), (3, 4), (4, 3), (5, 6), (6, 10), (7, 2), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 5
          exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 3, 0, 0] [0, 0, 9, 0, 5, 6, 2, 2, 0, 4, 0] [0, 1, 3, 8] [2, 4, 5, 6, 7, 9] [(0, 1), (1, 8), (2, 9), (3, 0), (4, 5), (5, 6), (6, 2), (7, 2), (8, 3), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 6
          exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 3, 0, 0] [0, 0, 9, 0, 6, 0, 2, 2, 0, 4, 0] [0, 1, 3, 8] [2, 4, 6, 7, 9] [(0, 1), (1, 8), (2, 9), (3, 0), (4, 6), (6, 2), (7, 2), (8, 3), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 7
          exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 3, 0, 0] [0, 0, 9, 0, 7, 0, 0, 2, 0, 4, 0] [0, 1, 3, 8] [2, 4, 7, 9] [(0, 1), (1, 8), (2, 9), (3, 0), (4, 7), (7, 2), (8, 3), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 8
          exact leaf M [5, 0, 0, 0, 0, 6, 10, 0, 0, 0, 0] [0, 0, 3, 4, 8, 0, 0, 2, 2, 0, 0] [0, 5, 6, 10] [2, 3, 4, 7, 8] [(0, 5), (2, 3), (3, 4), (4, 8), (5, 6), (6, 10), (7, 2), (8, 2), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
        · -- 4 -> 9
          exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 3, 0, 0] [0, 0, 9, 0, 9, 0, 0, 2, 0, 4, 0] [0, 1, 3, 8] [2, 4, 7, 9] [(0, 1), (1, 8), (2, 9), (3, 0), (4, 9), (7, 2), (8, 3), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 1 -> 9
        exact leaf M [1, 9, 0, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 3, 6, 0, 0, 2, 2, 0, 0, 0] [0, 1, 4, 9] [2, 3, 6, 7] [(0, 1), (1, 9), (2, 3), (3, 6), (4, 0), (6, 2), (7, 2), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 1 -> 10
        exact leaf M [1, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 6, 0, 0, 2, 2, 0, 0, 0] [0, 1, 10] [2, 3, 6, 7] [(0, 1), (1, 10), (2, 3), (3, 6), (6, 2), (7, 2), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 3 -> 7
    exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 7, 0, 0, 0, 8, 3, 0, 0] [0, 1, 2, 4, 9] [3, 7, 8] [(0, 1), (1, 2), (2, 9), (3, 7), (4, 0), (7, 8), (8, 3), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 3 -> 8
    exact leaf M [1, 2, 9, 0, 0, 0, 0, 0, 0, 4, 0] [0, 0, 0, 8, 0, 0, 0, 8, 3, 0, 0] [0, 1, 2, 4, 9] [3, 7, 8] [(0, 1), (1, 2), (2, 9), (3, 8), (4, 0), (7, 8), (8, 3), (9, 4)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 3 -> 9
    obtain ⟨w, e1, hwa, hwb⟩ := extra _ 2 7 (H 1 (by norm_num)).2.2
    obtain ⟨hlt, hne⟩ := (H 1 (by norm_num)).2.1 w e1
    have hw : w = 0 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 8 ∨ w = 9 ∨ w = 10 := by omega
    clear hlt hne hwa hwb
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · -- 1 -> 0
      exact leaf M [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 2, 0, 3, 0] [0, 1] [2, 3, 7, 9] [(0, 1), (1, 0), (2, 3), (3, 9), (7, 2), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 1 -> 3
      obtain ⟨w, e2, hwa, hwb⟩ := extra _ 3 9 (H 2 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (H 2 (by norm_num)).2.1 w e2
      have hw : w = 0 ∨ w = 1 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 10 := by omega
      clear hlt hne hwa hwb
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · -- 2 -> 0
        exact leaf M [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 8, 3, 3, 0] [0, 1, 2] [3, 7, 8, 9] [(0, 1), (1, 2), (2, 0), (3, 9), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 1
        exact leaf M [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 8, 3, 3, 0] [0, 1, 2] [3, 7, 8, 9] [(0, 1), (1, 2), (2, 1), (3, 9), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 4
        exact leaf M [1, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 8, 3, 3, 0] [0, 1, 2, 4] [3, 7, 8, 9] [(0, 1), (1, 2), (2, 4), (3, 9), (4, 0), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 5
        exact leaf M [1, 2, 5, 0, 0, 1, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 8, 3, 3, 0] [0, 1, 2, 5] [3, 7, 8, 9] [(0, 1), (1, 2), (2, 5), (3, 9), (5, 1), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 6
        exact leaf M [1, 2, 6, 0, 0, 0, 1, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 8, 3, 3, 0] [0, 1, 2, 6] [3, 7, 8, 9] [(0, 1), (1, 2), (2, 6), (3, 9), (6, 1), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 7
        exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 7, 0, 0, 0, 0, 2, 0, 0, 0] [0, 1, 3] [2, 7] [(0, 1), (1, 3), (2, 7), (3, 0), (7, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 8
        exact leaf M [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 8, 0, 0, 0, 0, 2, 2, 0, 0] [0, 1, 3] [2, 7, 8] [(0, 1), (1, 3), (2, 8), (3, 0), (7, 2), (8, 2)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 10
        exact leaf M [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 8, 3, 3, 0] [0, 1, 2, 10] [3, 7, 8, 9] [(0, 1), (1, 2), (2, 10), (3, 9), (7, 8), (8, 3), (9, 3), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 1 -> 4
      exact leaf M [1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 2, 0, 3, 0] [0, 1, 4] [2, 3, 7, 9] [(0, 1), (1, 4), (2, 3), (3, 9), (4, 0), (7, 2), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 1 -> 5
      exact leaf M [1, 5, 0, 0, 0, 1, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 2, 0, 3, 0] [0, 1, 5] [2, 3, 7, 9] [(0, 1), (1, 5), (2, 3), (3, 9), (5, 1), (7, 2), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 1 -> 6
      exact leaf M [1, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 2, 0, 3, 0] [0, 1, 6] [2, 3, 7, 9] [(0, 1), (1, 6), (2, 3), (3, 9), (6, 1), (7, 2), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 1 -> 8
      obtain ⟨w, e8, hwa, hwb⟩ := extra _ 2 3 (H 8 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (H 8 (by norm_num)).2.1 w e8
      have hw : w = 0 ∨ w = 1 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 9 ∨ w = 10 := by omega
      clear hlt hne hwa hwb
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · -- 8 -> 0
        exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 2, 0, 3, 0] [0, 1, 8] [2, 3, 7, 9] [(0, 1), (1, 8), (2, 3), (3, 9), (7, 2), (8, 0), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 8 -> 1
        exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0] [0, 0, 3, 9, 0, 0, 0, 2, 0, 3, 0] [0, 1, 8] [2, 3, 7, 9] [(0, 1), (1, 8), (2, 3), (3, 9), (7, 2), (8, 1), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 8 -> 4
        exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 4, 0, 0] [0, 0, 3, 9, 0, 0, 0, 2, 0, 3, 0] [0, 1, 4, 8] [2, 3, 7, 9] [(0, 1), (1, 8), (2, 3), (3, 9), (4, 0), (7, 2), (8, 4), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 8 -> 5
        exact leaf M [1, 8, 0, 0, 0, 1, 0, 0, 5, 0, 0] [0, 0, 3, 9, 0, 0, 0, 2, 0, 3, 0] [0, 1, 5, 8] [2, 3, 7, 9] [(0, 1), (1, 8), (2, 3), (3, 9), (5, 1), (7, 2), (8, 5), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 8 -> 6
        exact leaf M [1, 8, 0, 0, 0, 0, 1, 0, 6, 0, 0] [0, 0, 3, 9, 0, 0, 0, 2, 0, 3, 0] [0, 1, 6, 8] [2, 3, 7, 9] [(0, 1), (1, 8), (2, 3), (3, 9), (6, 1), (7, 2), (8, 6), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 8 -> 7
        exact leaf M [1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 8, 7, 0, 0] [0, 1, 2, 3] [7, 8] [(0, 1), (1, 2), (2, 3), (3, 0), (7, 8), (8, 7)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 8 -> 9
        exact leaf M [5, 0, 3, 0, 0, 6, 2, 0, 0, 0, 0] [0, 7, 0, 0, 10, 0, 0, 8, 9, 4, 1] [0, 2, 3, 5, 6] [1, 4, 7, 8, 9, 10] [(0, 5), (1, 7), (2, 3), (3, 0), (4, 10), (5, 6), (6, 2), (7, 8), (8, 9), (9, 4), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 8 -> 10
        exact leaf M [1, 8, 0, 0, 0, 0, 0, 0, 10, 0, 0] [0, 0, 3, 9, 0, 0, 0, 2, 0, 3, 0] [0, 1, 8, 10] [2, 3, 7, 9] [(0, 1), (1, 8), (2, 3), (3, 9), (7, 2), (8, 10), (9, 3), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 1 -> 9
      obtain ⟨w, e2, hwa, hwb⟩ := extra _ 3 9 (H 2 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (H 2 (by norm_num)).2.1 w e2
      have hw : w = 0 ∨ w = 1 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 10 := by omega
      clear hlt hne hwa hwb
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · -- 2 -> 0
        exact leaf M [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 8, 3, 3, 0] [0, 1, 2] [3, 7, 8, 9] [(0, 1), (1, 2), (2, 0), (3, 9), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 1
        exact leaf M [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 8, 3, 3, 0] [0, 1, 2] [3, 7, 8, 9] [(0, 1), (1, 2), (2, 1), (3, 9), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 4
        exact leaf M [1, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 8, 3, 3, 0] [0, 1, 2, 4] [3, 7, 8, 9] [(0, 1), (1, 2), (2, 4), (3, 9), (4, 0), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 5
        exact leaf M [1, 2, 5, 0, 0, 1, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 8, 3, 3, 0] [0, 1, 2, 5] [3, 7, 8, 9] [(0, 1), (1, 2), (2, 5), (3, 9), (5, 1), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 6
        exact leaf M [1, 2, 6, 0, 0, 0, 1, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 8, 3, 3, 0] [0, 1, 2, 6] [3, 7, 8, 9] [(0, 1), (1, 2), (2, 6), (3, 9), (6, 1), (7, 8), (8, 3), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 7
        exact leaf M [1, 9, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 0, 7, 0, 0, 0, 0, 2, 0, 0, 0] [0, 1, 3, 9] [2, 7] [(0, 1), (1, 9), (2, 7), (3, 0), (7, 2), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 8
        exact leaf M [1, 9, 0, 0, 0, 0, 0, 0, 0, 3, 0] [0, 0, 8, 0, 0, 0, 0, 2, 2, 0, 0] [0, 1, 3, 9] [2, 7, 8] [(0, 1), (1, 9), (2, 8), (3, 0), (7, 2), (8, 2), (9, 3)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
      · -- 2 -> 10
        exact leaf M [1, 2, 10, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 9, 0, 0, 0, 8, 3, 3, 0] [0, 1, 2, 10] [3, 7, 8, 9] [(0, 1), (1, 2), (2, 10), (3, 9), (7, 8), (8, 3), (9, 3), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
    · -- 1 -> 10
      exact leaf M [1, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 9, 0, 0, 0, 2, 0, 3, 0] [0, 1, 10] [2, 3, 7, 9] [(0, 1), (1, 10), (2, 3), (3, 9), (7, 2), (9, 3), (10, 0)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- 3 -> 10
    exact leaf M [5, 0, 9, 0, 0, 6, 2, 0, 0, 4, 0] [0, 7, 0, 10, 0, 0, 0, 8, 3, 0, 1] [0, 2, 4, 5, 6, 9] [1, 3, 7, 8, 10] [(0, 5), (1, 7), (2, 9), (3, 10), (4, 0), (5, 6), (6, 2), (7, 8), (8, 3), (9, 4), (10, 1)] (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide) (by decide) (by decide) (by decide) (by decide)
