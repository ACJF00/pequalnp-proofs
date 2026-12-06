import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28733_aux

def walk (s : List ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n + 1 => s.getD (walk s x n) 0

theorem key (M : List (List ℕ)) (s t A B : List ℕ)
    (hA : ∀ v ∈ A, s.getD v 0 ∈ A ∧ s.getD v 0 ∈ M.getD v [])
    (hB : ∀ v ∈ B, t.getD v 0 ∈ B ∧ t.getD v 0 ∈ M.getD v [])
    (h4 : 4 ∈ A) (h6 : 6 ∈ B) (hd : ∀ v ∈ A, v ∉ B) :
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have mA : ∀ i, walk s 4 i ∈ A := by
    intro i
    induction i with
    | zero => exact h4
    | succ n ih => exact (hA _ ih).1
  have mB : ∀ i, walk t 6 i ∈ B := by
    intro i
    induction i with
    | zero => exact h6
    | succ n ih => exact (hB _ ih).1
  refine ⟨walk s 4, walk t 6, rfl, rfl, fun i => ⟨(hA _ (mA i)).2, (hB _ (mB i)).2⟩, ?_⟩
  intro i j hij
  exact hd _ (mA i) (hij ▸ mB j)

theorem extra (L : List ℕ) (a b : ℕ) (h : 3 ≤ L.toFinset.card) : ∃ w ∈ L, w ≠ a ∧ w ≠ b := by
  by_contra hc
  push_neg at hc
  have hs : L.toFinset ⊆ insert a {b} := by
    intro x hx
    rw [List.mem_toFinset] at hx
    by_cases hxa : x = a
    · simp [hxa]
    · simp [hc x hx hxa]
  have h1 := Finset.card_le_card hs
  have h2 := Finset.card_insert_le a ({b} : Finset ℕ)
  rw [Finset.card_singleton] at h2
  omega

end PEqualNP.Outside.L_lib_28733_aux

open PEqualNP.Outside.L_lib_28733_aux in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_28733 : let N : List (List ℕ) := [[1, 5], [2, 7], [3, 4], [4, 8], [0, 9], [1, 6], [1, 2], [2, 3], [0, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  have f_0_1 : 1 ∈ M.getD 0 [] := (h 0 (by norm_num)).1 1 (by simp [N])
  have f_0_5 : 5 ∈ M.getD 0 [] := (h 0 (by norm_num)).1 5 (by simp [N])
  have f_1_2 : 2 ∈ M.getD 1 [] := (h 1 (by norm_num)).1 2 (by simp [N])
  have f_1_7 : 7 ∈ M.getD 1 [] := (h 1 (by norm_num)).1 7 (by simp [N])
  have f_2_3 : 3 ∈ M.getD 2 [] := (h 2 (by norm_num)).1 3 (by simp [N])
  have f_2_4 : 4 ∈ M.getD 2 [] := (h 2 (by norm_num)).1 4 (by simp [N])
  have f_3_4 : 4 ∈ M.getD 3 [] := (h 3 (by norm_num)).1 4 (by simp [N])
  have f_3_8 : 8 ∈ M.getD 3 [] := (h 3 (by norm_num)).1 8 (by simp [N])
  have f_4_0 : 0 ∈ M.getD 4 [] := (h 4 (by norm_num)).1 0 (by simp [N])
  have f_4_9 : 9 ∈ M.getD 4 [] := (h 4 (by norm_num)).1 9 (by simp [N])
  have f_5_1 : 1 ∈ M.getD 5 [] := (h 5 (by norm_num)).1 1 (by simp [N])
  have f_5_6 : 6 ∈ M.getD 5 [] := (h 5 (by norm_num)).1 6 (by simp [N])
  have f_6_1 : 1 ∈ M.getD 6 [] := (h 6 (by norm_num)).1 1 (by simp [N])
  have f_6_2 : 2 ∈ M.getD 6 [] := (h 6 (by norm_num)).1 2 (by simp [N])
  have f_7_2 : 2 ∈ M.getD 7 [] := (h 7 (by norm_num)).1 2 (by simp [N])
  have f_7_3 : 3 ∈ M.getD 7 [] := (h 7 (by norm_num)).1 3 (by simp [N])
  have f_8_0 : 0 ∈ M.getD 8 [] := (h 8 (by norm_num)).1 0 (by simp [N])
  have f_8_4 : 4 ∈ M.getD 8 [] := (h 8 (by norm_num)).1 4 (by simp [N])
  have f_9_0 : 0 ∈ M.getD 9 [] := (h 9 (by norm_num)).1 0 (by simp [N])
  have f_9_1 : 1 ∈ M.getD 9 [] := (h 9 (by norm_num)).1 1 (by simp [N])
  obtain ⟨x2, e2, ha, hb⟩ := extra (M.getD 2 []) 3 4 (h 2 (by norm_num)).2.2
  obtain ⟨hlt, hne⟩ := (h 2 (by norm_num)).2.1 x2 e2
  interval_cases x2
  · refine key M [0, 7, 0, 4, 9, 0, 0, 3, 0, 1] [5, 0, 0, 0, 0, 6, 2, 0, 0, 0] [1, 3, 4, 7, 9] [0, 2, 5, 6, 8] ?_ ?_ (by decide) (by decide) (by decide)
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, f_1_7⟩
      · exact ⟨by decide, f_3_4⟩
      · exact ⟨by decide, f_4_9⟩
      · exact ⟨by decide, f_7_3⟩
      · exact ⟨by decide, f_9_1⟩
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, f_0_5⟩
      · exact ⟨by decide, e2⟩
      · exact ⟨by decide, f_5_6⟩
      · exact ⟨by decide, f_6_2⟩
      · exact ⟨by decide, f_8_0⟩
  · obtain ⟨x5, e5, ha, hb⟩ := extra (M.getD 5 []) 1 6 (h 5 (by norm_num)).2.2
    obtain ⟨hlt, hne⟩ := (h 5 (by norm_num)).2.1 x5 e5
    interval_cases x5
    · refine key M [5, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 1, 0, 0, 0, 1, 2, 0, 1] [0, 4, 5] [1, 2, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨by decide, f_0_5⟩
        · exact ⟨by decide, f_4_0⟩
        · exact ⟨by decide, e5⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_1_2⟩
        · exact ⟨by decide, e2⟩
        · exact ⟨by decide, f_6_1⟩
        · exact ⟨by decide, f_7_2⟩
        · exact ⟨by decide, f_9_1⟩
    · exfalso; omega
    · obtain ⟨x7, e7, ha, hb⟩ := extra (M.getD 7 []) 2 3 (h 7 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (h 7 (by norm_num)).2.1 x7 e7
      interval_cases x7
      · obtain ⟨x8, e8, ha, hb⟩ := extra (M.getD 8 []) 0 4 (h 8 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (h 8 (by norm_num)).2.1 x8 e8
        interval_cases x8
        · exfalso; omega
        · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 8, 0, 0, 1, 3, 1, 1] [0, 2, 4, 5] [1, 3, 6, 7, 8, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_3⟩
            · exact ⟨by decide, e8⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [1, 7, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 8, 0, 2, 2, 0, 2, 0] [0, 1, 4, 7] [2, 3, 5, 6, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e7⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, e8⟩
        · refine key M [1, 7, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 8, 0, 2, 2, 0, 3, 0] [0, 1, 4, 7] [2, 3, 5, 6, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e7⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, e8⟩
        · exfalso; omega
        · refine key M [1, 7, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 8, 0, 2, 2, 0, 5, 0] [0, 1, 4, 7] [2, 3, 5, 6, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e7⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, e8⟩
        · refine key M [1, 7, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 8, 0, 2, 2, 0, 6, 0] [0, 1, 4, 7] [2, 3, 5, 6, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e7⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, e8⟩
        · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 8, 0, 0, 1, 3, 7, 1] [0, 2, 4, 5] [1, 3, 6, 7, 8, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_3⟩
            · exact ⟨by decide, e8⟩
            · exact ⟨by decide, f_9_1⟩
        · exfalso; omega
        · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 8, 0, 0, 1, 3, 9, 1] [0, 2, 4, 5] [1, 3, 6, 7, 8, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_3⟩
            · exact ⟨by decide, e8⟩
            · exact ⟨by decide, f_9_1⟩
      · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 0, 0, 0, 1, 1, 0, 1] [0, 2, 4, 5] [1, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_5⟩
          · exact ⟨by decide, f_2_4⟩
          · exact ⟨by decide, f_4_0⟩
          · exact ⟨by decide, e5⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_1_7⟩
          · exact ⟨by decide, f_6_1⟩
          · exact ⟨by decide, e7⟩
          · exact ⟨by decide, f_9_1⟩
      · exfalso; omega
      · exfalso; omega
      · refine key M [0, 7, 0, 0, 9, 0, 0, 4, 0, 1] [5, 0, 3, 8, 0, 2, 2, 0, 0, 0] [1, 4, 7, 9] [0, 2, 3, 5, 6, 8] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_1_7⟩
          · exact ⟨by decide, f_4_9⟩
          · exact ⟨by decide, e7⟩
          · exact ⟨by decide, f_9_1⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_5⟩
          · exact ⟨by decide, f_2_3⟩
          · exact ⟨by decide, f_3_8⟩
          · exact ⟨by decide, e5⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_8_0⟩
      · obtain ⟨x0, e0, ha, hb⟩ := extra (M.getD 0 []) 1 5 (h 0 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (h 0 (by norm_num)).2.1 x0 e0
        interval_cases x0
        · exfalso; omega
        · exfalso; omega
        · refine key M [2, 0, 4, 0, 0, 0, 0, 0, 0, 0] [0, 7, 0, 0, 0, 1, 1, 5, 0, 1] [0, 2, 4] [1, 5, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, e0⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [3, 0, 0, 4, 0, 0, 0, 0, 0, 0] [0, 2, 1, 0, 0, 1, 1, 2, 0, 1] [0, 3, 4] [1, 2, 5, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, e0⟩
            · exact ⟨by decide, f_3_4⟩
            · exact ⟨by decide, f_4_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [4, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 1, 0, 0, 1, 1, 2, 0, 1] [0, 4] [1, 2, 5, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨by decide, e0⟩
            · exact ⟨by decide, f_4_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, f_9_1⟩
        · exfalso; omega
        · refine key M [0, 7, 0, 0, 9, 1, 0, 5, 0, 1] [6, 0, 3, 8, 0, 0, 2, 0, 0, 0] [1, 4, 5, 7, 9] [0, 2, 3, 6, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_9⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_9_1⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, e0⟩
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, f_8_0⟩
        · refine key M [7, 0, 0, 4, 0, 0, 0, 3, 0, 0] [0, 2, 1, 0, 0, 1, 1, 0, 0, 1] [0, 3, 4, 7] [1, 2, 5, 6, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, e0⟩
            · exact ⟨by decide, f_3_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, f_7_3⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [8, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 1, 0, 0, 1, 1, 2, 0, 1] [0, 4, 8] [1, 2, 5, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, e0⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, f_8_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 1, 0, 0, 1, 1, 2, 0, 0] [0, 4, 9] [1, 2, 5, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, e0⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, f_9_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
      · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 0, 0, 0, 1, 6, 0, 1] [0, 2, 4, 5] [1, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_5⟩
          · exact ⟨by decide, f_2_4⟩
          · exact ⟨by decide, f_4_0⟩
          · exact ⟨by decide, e5⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_1_7⟩
          · exact ⟨by decide, f_6_1⟩
          · exact ⟨by decide, e7⟩
          · exact ⟨by decide, f_9_1⟩
      · exfalso; omega
      · obtain ⟨x3, e3, ha, hb⟩ := extra (M.getD 3 []) 4 8 (h 3 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (h 3 (by norm_num)).2.1 x3 e3
        interval_cases x3
        · refine key M [0, 7, 0, 0, 9, 0, 0, 8, 4, 1] [5, 0, 3, 0, 0, 2, 2, 0, 0, 0] [1, 4, 7, 8, 9] [0, 2, 3, 5, 6] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_9⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_8_4⟩
            · exact ⟨by decide, f_9_1⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, e3⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_6_2⟩
        · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 1, 0, 0, 1, 3, 0, 1] [0, 2, 4, 5] [1, 3, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, e3⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_3⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [1, 7, 0, 0, 0, 0, 0, 8, 0, 0] [0, 0, 3, 2, 0, 2, 2, 0, 0, 0] [0, 1, 4, 7, 8] [2, 3, 5, 6] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_8_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, e3⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_6_2⟩
        · exfalso; omega
        · exfalso; omega
        · refine key M [1, 7, 0, 0, 0, 0, 0, 8, 0, 0] [0, 0, 3, 5, 0, 2, 2, 0, 0, 0] [0, 1, 4, 7, 8] [2, 3, 5, 6] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_8_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, e3⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_6_2⟩
        · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 6, 0, 0, 1, 3, 0, 1] [0, 2, 4, 5] [1, 3, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, e3⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_3⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 7, 0, 0, 1, 3, 0, 1] [0, 2, 4, 5] [1, 3, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, e3⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_3⟩
            · exact ⟨by decide, f_9_1⟩
        · exfalso; omega
        · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 9, 0, 0, 1, 3, 0, 1] [0, 2, 4, 5] [1, 3, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, e3⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_3⟩
            · exact ⟨by decide, f_9_1⟩
      · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 0, 0, 0, 1, 9, 0, 1] [0, 2, 4, 5] [1, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_5⟩
          · exact ⟨by decide, f_2_4⟩
          · exact ⟨by decide, f_4_0⟩
          · exact ⟨by decide, e5⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_1_7⟩
          · exact ⟨by decide, f_6_1⟩
          · exact ⟨by decide, e7⟩
          · exact ⟨by decide, f_9_1⟩
    · refine key M [5, 0, 0, 4, 0, 3, 0, 0, 0, 0] [0, 2, 1, 0, 0, 0, 1, 2, 0, 1] [0, 3, 4, 5] [1, 2, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_0_5⟩
        · exact ⟨by decide, f_3_4⟩
        · exact ⟨by decide, f_4_0⟩
        · exact ⟨by decide, e5⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_1_2⟩
        · exact ⟨by decide, e2⟩
        · exact ⟨by decide, f_6_1⟩
        · exact ⟨by decide, f_7_2⟩
        · exact ⟨by decide, f_9_1⟩
    · refine key M [5, 0, 0, 0, 0, 4, 0, 0, 0, 0] [0, 2, 1, 0, 0, 0, 1, 2, 0, 1] [0, 4, 5] [1, 2, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨by decide, f_0_5⟩
        · exact ⟨by decide, f_4_0⟩
        · exact ⟨by decide, e5⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_1_2⟩
        · exact ⟨by decide, e2⟩
        · exact ⟨by decide, f_6_1⟩
        · exact ⟨by decide, f_7_2⟩
        · exact ⟨by decide, f_9_1⟩
    · exfalso; omega
    · exfalso; omega
    · refine key M [5, 0, 0, 4, 0, 7, 0, 3, 0, 0] [0, 2, 1, 0, 0, 0, 1, 0, 0, 1] [0, 3, 4, 5, 7] [1, 2, 6, 9] ?_ ?_ (by decide) (by decide) (by decide)
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_0_5⟩
        · exact ⟨by decide, f_3_4⟩
        · exact ⟨by decide, f_4_0⟩
        · exact ⟨by decide, e5⟩
        · exact ⟨by decide, f_7_3⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_1_2⟩
        · exact ⟨by decide, e2⟩
        · exact ⟨by decide, f_6_1⟩
        · exact ⟨by decide, f_9_1⟩
    · refine key M [5, 0, 0, 0, 0, 8, 0, 0, 0, 0] [0, 2, 1, 0, 0, 0, 1, 2, 0, 1] [0, 4, 5, 8] [1, 2, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_0_5⟩
        · exact ⟨by decide, f_4_0⟩
        · exact ⟨by decide, e5⟩
        · exact ⟨by decide, f_8_0⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_1_2⟩
        · exact ⟨by decide, e2⟩
        · exact ⟨by decide, f_6_1⟩
        · exact ⟨by decide, f_7_2⟩
        · exact ⟨by decide, f_9_1⟩
    · refine key M [5, 0, 0, 0, 0, 9, 0, 0, 0, 0] [0, 2, 1, 0, 0, 0, 1, 2, 0, 0] [0, 4, 5, 9] [1, 2, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_0_5⟩
        · exact ⟨by decide, f_4_0⟩
        · exact ⟨by decide, e5⟩
        · exact ⟨by decide, f_9_0⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_1_2⟩
        · exact ⟨by decide, e2⟩
        · exact ⟨by decide, f_6_1⟩
        · exact ⟨by decide, f_7_2⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · refine key M [1, 7, 0, 4, 0, 0, 0, 3, 0, 0] [0, 0, 5, 0, 0, 6, 2, 0, 0, 0] [0, 1, 3, 4, 7] [2, 5, 6] ?_ ?_ (by decide) (by decide) (by decide)
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, f_0_1⟩
      · exact ⟨by decide, f_1_7⟩
      · exact ⟨by decide, f_3_4⟩
      · exact ⟨by decide, f_4_0⟩
      · exact ⟨by decide, f_7_3⟩
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨by decide, e2⟩
      · exact ⟨by decide, f_5_6⟩
      · exact ⟨by decide, f_6_2⟩
  · refine key M [1, 7, 0, 4, 0, 0, 0, 3, 0, 0] [0, 0, 6, 0, 0, 6, 2, 0, 0, 0] [0, 1, 3, 4, 7] [2, 5, 6] ?_ ?_ (by decide) (by decide) (by decide)
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, f_0_1⟩
      · exact ⟨by decide, f_1_7⟩
      · exact ⟨by decide, f_3_4⟩
      · exact ⟨by decide, f_4_0⟩
      · exact ⟨by decide, f_7_3⟩
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨by decide, e2⟩
      · exact ⟨by decide, f_5_6⟩
      · exact ⟨by decide, f_6_2⟩
  · obtain ⟨x0, e0, ha, hb⟩ := extra (M.getD 0 []) 1 5 (h 0 (by norm_num)).2.2
    obtain ⟨hlt, hne⟩ := (h 0 (by norm_num)).2.1 x0 e0
    interval_cases x0
    · exfalso; omega
    · exfalso; omega
    · obtain ⟨x1, e1, ha, hb⟩ := extra (M.getD 1 []) 2 7 (h 1 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (h 1 (by norm_num)).2.1 x1 e1
      interval_cases x1
      · refine key M [1, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 7, 0, 0, 6, 2, 2, 0, 0] [0, 1, 4] [2, 5, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_4_0⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e2⟩
          · exact ⟨by decide, f_5_6⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_7_2⟩
      · exfalso; omega
      · exfalso; omega
      · refine key M [1, 3, 0, 4, 0, 0, 0, 0, 0, 0] [0, 0, 7, 0, 0, 6, 2, 2, 0, 0] [0, 1, 3, 4] [2, 5, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_3_4⟩
          · exact ⟨by decide, f_4_0⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e2⟩
          · exact ⟨by decide, f_5_6⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_7_2⟩
      · refine key M [1, 4, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 7, 0, 0, 6, 2, 2, 0, 0] [0, 1, 4] [2, 5, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_4_0⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e2⟩
          · exact ⟨by decide, f_5_6⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_7_2⟩
      · refine key M [2, 0, 4, 0, 0, 0, 0, 0, 0, 0] [0, 5, 0, 0, 0, 1, 1, 0, 0, 1] [0, 2, 4] [1, 5, 6, 9] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨by decide, e0⟩
          · exact ⟨by decide, f_2_4⟩
          · exact ⟨by decide, f_4_0⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_5_1⟩
          · exact ⟨by decide, f_6_1⟩
          · exact ⟨by decide, f_9_1⟩
      · refine key M [2, 0, 4, 0, 0, 0, 0, 0, 0, 0] [0, 6, 0, 0, 0, 1, 1, 0, 0, 1] [0, 2, 4] [1, 5, 6, 9] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨by decide, e0⟩
          · exact ⟨by decide, f_2_4⟩
          · exact ⟨by decide, f_4_0⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_5_1⟩
          · exact ⟨by decide, f_6_1⟩
          · exact ⟨by decide, f_9_1⟩
      · exfalso; omega
      · refine key M [1, 8, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 7, 0, 0, 6, 2, 2, 0, 0] [0, 1, 4, 8] [2, 5, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_4_0⟩
          · exact ⟨by decide, f_8_0⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e2⟩
          · exact ⟨by decide, f_5_6⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_7_2⟩
      · refine key M [2, 0, 4, 0, 0, 0, 0, 0, 0, 0] [0, 9, 0, 0, 0, 1, 1, 0, 0, 1] [0, 2, 4] [1, 5, 6, 9] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨by decide, e0⟩
          · exact ⟨by decide, f_2_4⟩
          · exact ⟨by decide, f_4_0⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_5_1⟩
          · exact ⟨by decide, f_6_1⟩
          · exact ⟨by decide, f_9_1⟩
    · refine key M [3, 0, 0, 4, 0, 0, 0, 0, 0, 0] [0, 2, 7, 0, 0, 1, 1, 2, 0, 1] [0, 3, 4] [1, 2, 5, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨by decide, e0⟩
        · exact ⟨by decide, f_3_4⟩
        · exact ⟨by decide, f_4_0⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_1_2⟩
        · exact ⟨by decide, e2⟩
        · exact ⟨by decide, f_5_1⟩
        · exact ⟨by decide, f_6_1⟩
        · exact ⟨by decide, f_7_2⟩
        · exact ⟨by decide, f_9_1⟩
    · refine key M [4, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 7, 0, 0, 1, 1, 2, 0, 1] [0, 4] [1, 2, 5, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨by decide, e0⟩
        · exact ⟨by decide, f_4_0⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_1_2⟩
        · exact ⟨by decide, e2⟩
        · exact ⟨by decide, f_5_1⟩
        · exact ⟨by decide, f_6_1⟩
        · exact ⟨by decide, f_7_2⟩
        · exact ⟨by decide, f_9_1⟩
    · exfalso; omega
    · obtain ⟨x1, e1, ha, hb⟩ := extra (M.getD 1 []) 2 7 (h 1 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (h 1 (by norm_num)).2.1 x1 e1
      interval_cases x1
      · refine key M [1, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 7, 0, 0, 6, 2, 2, 0, 0] [0, 1, 4] [2, 5, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_4_0⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e2⟩
          · exact ⟨by decide, f_5_6⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_7_2⟩
      · exfalso; omega
      · exfalso; omega
      · refine key M [1, 3, 0, 4, 0, 0, 0, 0, 0, 0] [0, 0, 7, 0, 0, 6, 2, 2, 0, 0] [0, 1, 3, 4] [2, 5, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_3_4⟩
          · exact ⟨by decide, f_4_0⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e2⟩
          · exact ⟨by decide, f_5_6⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_7_2⟩
      · refine key M [1, 4, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 7, 0, 0, 6, 2, 2, 0, 0] [0, 1, 4] [2, 5, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_4_0⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e2⟩
          · exact ⟨by decide, f_5_6⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_7_2⟩
      · refine key M [1, 5, 0, 0, 0, 1, 0, 0, 0, 0] [0, 0, 7, 0, 0, 0, 2, 2, 0, 0] [0, 1, 4, 5] [2, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_4_0⟩
          · exact ⟨by decide, f_5_1⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨by decide, e2⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_7_2⟩
      · obtain ⟨x5, e5, ha, hb⟩ := extra (M.getD 5 []) 1 6 (h 5 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (h 5 (by norm_num)).2.1 x5 e5
        interval_cases x5
        · refine key M [5, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 7, 0, 0, 0, 1, 2, 0, 1] [0, 4, 5] [1, 2, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, f_9_1⟩
        · exfalso; omega
        · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 6, 0, 0, 0, 0, 1, 0, 0, 1] [0, 2, 4, 5] [1, 6, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, e1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [5, 0, 0, 4, 0, 3, 0, 0, 0, 0] [0, 2, 7, 0, 0, 0, 1, 2, 0, 1] [0, 3, 4, 5] [1, 2, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_3_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [5, 0, 0, 0, 0, 4, 0, 0, 0, 0] [0, 2, 7, 0, 0, 0, 1, 2, 0, 1] [0, 4, 5] [1, 2, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, f_9_1⟩
        · exfalso; omega
        · exfalso; omega
        · refine key M [5, 0, 4, 0, 0, 7, 0, 2, 0, 0] [0, 6, 0, 0, 0, 0, 1, 0, 0, 1] [0, 2, 4, 5, 7] [1, 6, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_7_2⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, e1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [5, 0, 0, 0, 0, 8, 0, 0, 0, 0] [0, 2, 7, 0, 0, 0, 1, 2, 0, 1] [0, 4, 5, 8] [1, 2, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_8_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [5, 0, 0, 0, 0, 9, 0, 0, 0, 0] [0, 2, 7, 0, 0, 0, 1, 2, 0, 0] [0, 4, 5, 9] [1, 2, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_9_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
      · exfalso; omega
      · refine key M [1, 8, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 7, 0, 0, 6, 2, 2, 0, 0] [0, 1, 4, 8] [2, 5, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_4_0⟩
          · exact ⟨by decide, f_8_0⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e2⟩
          · exact ⟨by decide, f_5_6⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_7_2⟩
      · refine key M [0, 9, 0, 0, 9, 0, 0, 0, 0, 1] [5, 0, 3, 8, 0, 6, 2, 2, 0, 0] [1, 4, 9] [0, 2, 3, 5, 6, 7, 8] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_4_9⟩
          · exact ⟨by decide, f_9_1⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_5⟩
          · exact ⟨by decide, f_2_3⟩
          · exact ⟨by decide, f_3_8⟩
          · exact ⟨by decide, f_5_6⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_7_2⟩
          · exact ⟨by decide, f_8_0⟩
    · obtain ⟨x1, e1, ha, hb⟩ := extra (M.getD 1 []) 2 7 (h 1 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (h 1 (by norm_num)).2.1 x1 e1
      interval_cases x1
      · refine key M [1, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 7, 0, 0, 6, 2, 2, 0, 0] [0, 1, 4] [2, 5, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_4_0⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e2⟩
          · exact ⟨by decide, f_5_6⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_7_2⟩
      · exfalso; omega
      · exfalso; omega
      · refine key M [1, 3, 0, 4, 0, 0, 0, 0, 0, 0] [0, 0, 7, 0, 0, 6, 2, 2, 0, 0] [0, 1, 3, 4] [2, 5, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_3_4⟩
          · exact ⟨by decide, f_4_0⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e2⟩
          · exact ⟨by decide, f_5_6⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_7_2⟩
      · refine key M [1, 4, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 7, 0, 0, 6, 2, 2, 0, 0] [0, 1, 4] [2, 5, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_4_0⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e2⟩
          · exact ⟨by decide, f_5_6⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_7_2⟩
      · refine key M [1, 5, 0, 0, 0, 1, 0, 0, 0, 0] [0, 0, 7, 0, 0, 0, 2, 2, 0, 0] [0, 1, 4, 5] [2, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_4_0⟩
          · exact ⟨by decide, f_5_1⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨by decide, e2⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_7_2⟩
      · refine key M [7, 0, 4, 0, 0, 0, 0, 2, 0, 0] [0, 6, 0, 0, 0, 1, 1, 0, 0, 1] [0, 2, 4, 7] [1, 5, 6, 9] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e0⟩
          · exact ⟨by decide, f_2_4⟩
          · exact ⟨by decide, f_4_0⟩
          · exact ⟨by decide, f_7_2⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_5_1⟩
          · exact ⟨by decide, f_6_1⟩
          · exact ⟨by decide, f_9_1⟩
      · exfalso; omega
      · refine key M [1, 8, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 7, 0, 0, 6, 2, 2, 0, 0] [0, 1, 4, 8] [2, 5, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_4_0⟩
          · exact ⟨by decide, f_8_0⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e2⟩
          · exact ⟨by decide, f_5_6⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_7_2⟩
      · refine key M [0, 9, 0, 0, 9, 0, 0, 0, 0, 1] [5, 0, 3, 8, 0, 6, 2, 2, 0, 0] [1, 4, 9] [0, 2, 3, 5, 6, 7, 8] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨by decide, e1⟩
          · exact ⟨by decide, f_4_9⟩
          · exact ⟨by decide, f_9_1⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_5⟩
          · exact ⟨by decide, f_2_3⟩
          · exact ⟨by decide, f_3_8⟩
          · exact ⟨by decide, f_5_6⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_7_2⟩
          · exact ⟨by decide, f_8_0⟩
    · refine key M [8, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 7, 0, 0, 1, 1, 2, 0, 1] [0, 4, 8] [1, 2, 5, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨by decide, e0⟩
        · exact ⟨by decide, f_4_0⟩
        · exact ⟨by decide, f_8_0⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_1_2⟩
        · exact ⟨by decide, e2⟩
        · exact ⟨by decide, f_5_1⟩
        · exact ⟨by decide, f_6_1⟩
        · exact ⟨by decide, f_7_2⟩
        · exact ⟨by decide, f_9_1⟩
    · refine key M [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 7, 0, 0, 1, 1, 2, 0, 0] [0, 4, 9] [1, 2, 5, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨by decide, e0⟩
        · exact ⟨by decide, f_4_0⟩
        · exact ⟨by decide, f_9_0⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_1_2⟩
        · exact ⟨by decide, e2⟩
        · exact ⟨by decide, f_5_1⟩
        · exact ⟨by decide, f_6_1⟩
        · exact ⟨by decide, f_7_2⟩
  · refine key M [0, 7, 0, 4, 9, 0, 0, 3, 0, 1] [5, 0, 8, 0, 0, 6, 2, 0, 0, 0] [1, 3, 4, 7, 9] [0, 2, 5, 6, 8] ?_ ?_ (by decide) (by decide) (by decide)
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, f_1_7⟩
      · exact ⟨by decide, f_3_4⟩
      · exact ⟨by decide, f_4_9⟩
      · exact ⟨by decide, f_7_3⟩
      · exact ⟨by decide, f_9_1⟩
    · intro v hv
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, f_0_5⟩
      · exact ⟨by decide, e2⟩
      · exact ⟨by decide, f_5_6⟩
      · exact ⟨by decide, f_6_2⟩
      · exact ⟨by decide, f_8_0⟩
  · obtain ⟨x5, e5, ha, hb⟩ := extra (M.getD 5 []) 1 6 (h 5 (by norm_num)).2.2
    obtain ⟨hlt, hne⟩ := (h 5 (by norm_num)).2.1 x5 e5
    interval_cases x5
    · refine key M [5, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 9, 0, 0, 0, 1, 2, 0, 1] [0, 4, 5] [1, 2, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨by decide, f_0_5⟩
        · exact ⟨by decide, f_4_0⟩
        · exact ⟨by decide, e5⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_1_2⟩
        · exact ⟨by decide, e2⟩
        · exact ⟨by decide, f_6_1⟩
        · exact ⟨by decide, f_7_2⟩
        · exact ⟨by decide, f_9_1⟩
    · exfalso; omega
    · obtain ⟨x7, e7, ha, hb⟩ := extra (M.getD 7 []) 2 3 (h 7 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (h 7 (by norm_num)).2.1 x7 e7
      interval_cases x7
      · obtain ⟨x8, e8, ha, hb⟩ := extra (M.getD 8 []) 0 4 (h 8 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (h 8 (by norm_num)).2.1 x8 e8
        interval_cases x8
        · exfalso; omega
        · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 8, 0, 0, 1, 3, 1, 1] [0, 2, 4, 5] [1, 3, 6, 7, 8, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_3⟩
            · exact ⟨by decide, e8⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [1, 7, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 8, 0, 2, 2, 0, 2, 0] [0, 1, 4, 7] [2, 3, 5, 6, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e7⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, e8⟩
        · refine key M [1, 7, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 8, 0, 2, 2, 0, 3, 0] [0, 1, 4, 7] [2, 3, 5, 6, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e7⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, e8⟩
        · exfalso; omega
        · refine key M [1, 7, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 8, 0, 2, 2, 0, 5, 0] [0, 1, 4, 7] [2, 3, 5, 6, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e7⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, e8⟩
        · refine key M [1, 7, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 3, 8, 0, 2, 2, 0, 6, 0] [0, 1, 4, 7] [2, 3, 5, 6, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e7⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, e8⟩
        · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 8, 0, 0, 1, 3, 7, 1] [0, 2, 4, 5] [1, 3, 6, 7, 8, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_3⟩
            · exact ⟨by decide, e8⟩
            · exact ⟨by decide, f_9_1⟩
        · exfalso; omega
        · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 8, 0, 0, 1, 3, 9, 1] [0, 2, 4, 5] [1, 3, 6, 7, 8, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_3⟩
            · exact ⟨by decide, e8⟩
            · exact ⟨by decide, f_9_1⟩
      · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 0, 0, 0, 1, 1, 0, 1] [0, 2, 4, 5] [1, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_5⟩
          · exact ⟨by decide, f_2_4⟩
          · exact ⟨by decide, f_4_0⟩
          · exact ⟨by decide, e5⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_1_7⟩
          · exact ⟨by decide, f_6_1⟩
          · exact ⟨by decide, e7⟩
          · exact ⟨by decide, f_9_1⟩
      · exfalso; omega
      · exfalso; omega
      · refine key M [0, 7, 0, 0, 9, 0, 0, 4, 0, 1] [5, 0, 3, 8, 0, 2, 2, 0, 0, 0] [1, 4, 7, 9] [0, 2, 3, 5, 6, 8] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_1_7⟩
          · exact ⟨by decide, f_4_9⟩
          · exact ⟨by decide, e7⟩
          · exact ⟨by decide, f_9_1⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_5⟩
          · exact ⟨by decide, f_2_3⟩
          · exact ⟨by decide, f_3_8⟩
          · exact ⟨by decide, e5⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, f_8_0⟩
      · obtain ⟨x0, e0, ha, hb⟩ := extra (M.getD 0 []) 1 5 (h 0 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (h 0 (by norm_num)).2.1 x0 e0
        interval_cases x0
        · exfalso; omega
        · exfalso; omega
        · refine key M [2, 0, 4, 0, 0, 0, 0, 0, 0, 0] [0, 7, 0, 0, 0, 1, 1, 5, 0, 1] [0, 2, 4] [1, 5, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, e0⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [3, 0, 0, 4, 0, 0, 0, 0, 0, 0] [0, 2, 9, 0, 0, 1, 1, 2, 0, 1] [0, 3, 4] [1, 2, 5, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, e0⟩
            · exact ⟨by decide, f_3_4⟩
            · exact ⟨by decide, f_4_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [4, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 9, 0, 0, 1, 1, 2, 0, 1] [0, 4] [1, 2, 5, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨by decide, e0⟩
            · exact ⟨by decide, f_4_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, f_9_1⟩
        · exfalso; omega
        · refine key M [0, 7, 0, 0, 9, 1, 0, 5, 0, 1] [6, 0, 3, 8, 0, 0, 2, 0, 0, 0] [1, 4, 5, 7, 9] [0, 2, 3, 6, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_9⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_9_1⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, e0⟩
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, f_8_0⟩
        · refine key M [7, 0, 0, 4, 0, 0, 0, 3, 0, 0] [0, 2, 9, 0, 0, 1, 1, 0, 0, 1] [0, 3, 4, 7] [1, 2, 5, 6, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, e0⟩
            · exact ⟨by decide, f_3_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, f_7_3⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [8, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 2, 9, 0, 0, 1, 1, 2, 0, 1] [0, 4, 8] [1, 2, 5, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, e0⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, f_8_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [9, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 7, 0, 0, 0, 1, 1, 5, 0, 0] [0, 4, 9] [1, 5, 6, 7] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, e0⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, f_9_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, e7⟩
      · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 0, 0, 0, 1, 6, 0, 1] [0, 2, 4, 5] [1, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_5⟩
          · exact ⟨by decide, f_2_4⟩
          · exact ⟨by decide, f_4_0⟩
          · exact ⟨by decide, e5⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_1_7⟩
          · exact ⟨by decide, f_6_1⟩
          · exact ⟨by decide, e7⟩
          · exact ⟨by decide, f_9_1⟩
      · exfalso; omega
      · obtain ⟨x3, e3, ha, hb⟩ := extra (M.getD 3 []) 4 8 (h 3 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (h 3 (by norm_num)).2.1 x3 e3
        interval_cases x3
        · refine key M [0, 7, 0, 0, 9, 0, 0, 8, 4, 1] [5, 0, 3, 0, 0, 2, 2, 0, 0, 0] [1, 4, 7, 8, 9] [0, 2, 3, 5, 6] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_9⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_8_4⟩
            · exact ⟨by decide, f_9_1⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, e3⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_6_2⟩
        · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 1, 0, 0, 1, 3, 0, 1] [0, 2, 4, 5] [1, 3, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, e3⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_3⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [1, 7, 0, 0, 0, 0, 0, 8, 0, 0] [0, 0, 3, 2, 0, 2, 2, 0, 0, 0] [0, 1, 4, 7, 8] [2, 3, 5, 6] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_8_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, e3⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_6_2⟩
        · exfalso; omega
        · exfalso; omega
        · refine key M [1, 7, 0, 0, 0, 0, 0, 8, 0, 0] [0, 0, 3, 5, 0, 2, 2, 0, 0, 0] [0, 1, 4, 7, 8] [2, 3, 5, 6] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_8_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, e3⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_6_2⟩
        · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 6, 0, 0, 1, 3, 0, 1] [0, 2, 4, 5] [1, 3, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, e3⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_3⟩
            · exact ⟨by decide, f_9_1⟩
        · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 7, 0, 0, 1, 3, 0, 1] [0, 2, 4, 5] [1, 3, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, e3⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_3⟩
            · exact ⟨by decide, f_9_1⟩
        · exfalso; omega
        · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 9, 0, 0, 1, 3, 0, 1] [0, 2, 4, 5] [1, 3, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, e3⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_3⟩
            · exact ⟨by decide, f_9_1⟩
      · refine key M [5, 0, 4, 0, 0, 2, 0, 0, 0, 0] [0, 7, 0, 0, 0, 0, 1, 9, 0, 1] [0, 2, 4, 5] [1, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_5⟩
          · exact ⟨by decide, f_2_4⟩
          · exact ⟨by decide, f_4_0⟩
          · exact ⟨by decide, e5⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_1_7⟩
          · exact ⟨by decide, f_6_1⟩
          · exact ⟨by decide, e7⟩
          · exact ⟨by decide, f_9_1⟩
    · refine key M [5, 0, 0, 4, 0, 3, 0, 0, 0, 0] [0, 2, 9, 0, 0, 0, 1, 2, 0, 1] [0, 3, 4, 5] [1, 2, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_0_5⟩
        · exact ⟨by decide, f_3_4⟩
        · exact ⟨by decide, f_4_0⟩
        · exact ⟨by decide, e5⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_1_2⟩
        · exact ⟨by decide, e2⟩
        · exact ⟨by decide, f_6_1⟩
        · exact ⟨by decide, f_7_2⟩
        · exact ⟨by decide, f_9_1⟩
    · refine key M [5, 0, 0, 0, 0, 4, 0, 0, 0, 0] [0, 2, 9, 0, 0, 0, 1, 2, 0, 1] [0, 4, 5] [1, 2, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨by decide, f_0_5⟩
        · exact ⟨by decide, f_4_0⟩
        · exact ⟨by decide, e5⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_1_2⟩
        · exact ⟨by decide, e2⟩
        · exact ⟨by decide, f_6_1⟩
        · exact ⟨by decide, f_7_2⟩
        · exact ⟨by decide, f_9_1⟩
    · exfalso; omega
    · exfalso; omega
    · refine key M [5, 0, 0, 4, 0, 7, 0, 3, 0, 0] [0, 2, 9, 0, 0, 0, 1, 0, 0, 1] [0, 3, 4, 5, 7] [1, 2, 6, 9] ?_ ?_ (by decide) (by decide) (by decide)
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_0_5⟩
        · exact ⟨by decide, f_3_4⟩
        · exact ⟨by decide, f_4_0⟩
        · exact ⟨by decide, e5⟩
        · exact ⟨by decide, f_7_3⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_1_2⟩
        · exact ⟨by decide, e2⟩
        · exact ⟨by decide, f_6_1⟩
        · exact ⟨by decide, f_9_1⟩
    · refine key M [5, 0, 0, 0, 0, 8, 0, 0, 0, 0] [0, 2, 9, 0, 0, 0, 1, 2, 0, 1] [0, 4, 5, 8] [1, 2, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_0_5⟩
        · exact ⟨by decide, f_4_0⟩
        · exact ⟨by decide, e5⟩
        · exact ⟨by decide, f_8_0⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by decide, f_1_2⟩
        · exact ⟨by decide, e2⟩
        · exact ⟨by decide, f_6_1⟩
        · exact ⟨by decide, f_7_2⟩
        · exact ⟨by decide, f_9_1⟩
    · obtain ⟨x9, e9, ha, hb⟩ := extra (M.getD 9 []) 0 1 (h 9 (by norm_num)).2.2
      obtain ⟨hlt, hne⟩ := (h 9 (by norm_num)).2.1 x9 e9
      interval_cases x9
      · exfalso; omega
      · exfalso; omega
      · refine key M [0, 0, 4, 0, 9, 0, 0, 0, 0, 2] [1, 7, 0, 8, 0, 1, 1, 3, 0, 0] [2, 4, 9] [0, 1, 3, 5, 6, 7, 8] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨by decide, f_2_4⟩
          · exact ⟨by decide, f_4_9⟩
          · exact ⟨by decide, e9⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, f_1_7⟩
          · exact ⟨by decide, f_3_8⟩
          · exact ⟨by decide, f_5_1⟩
          · exact ⟨by decide, f_6_1⟩
          · exact ⟨by decide, f_7_3⟩
          · exact ⟨by decide, f_8_0⟩
      · obtain ⟨x7, e7, ha, hb⟩ := extra (M.getD 7 []) 2 3 (h 7 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (h 7 (by norm_num)).2.1 x7 e7
        interval_cases x7
        · refine key M [0, 0, 0, 4, 9, 0, 0, 0, 0, 3] [1, 7, 0, 0, 0, 1, 1, 0, 0, 0] [3, 4, 9] [0, 1, 5, 6, 7, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, f_3_4⟩
            · exact ⟨by decide, f_4_9⟩
            · exact ⟨by decide, e9⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_8_0⟩
        · refine key M [0, 0, 0, 4, 9, 0, 0, 0, 0, 3] [1, 7, 0, 0, 0, 1, 1, 1, 0, 0] [3, 4, 9] [0, 1, 5, 6, 7, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, f_3_4⟩
            · exact ⟨by decide, f_4_9⟩
            · exact ⟨by decide, e9⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_8_0⟩
        · exfalso; omega
        · exfalso; omega
        · refine key M [0, 7, 0, 0, 9, 0, 0, 4, 0, 1] [5, 0, 3, 8, 0, 6, 2, 0, 0, 0] [1, 4, 7, 9] [0, 2, 3, 5, 6, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_9⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_9_1⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, f_5_6⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, f_8_0⟩
        · refine key M [0, 0, 0, 4, 9, 0, 0, 0, 0, 3] [1, 7, 0, 0, 0, 1, 1, 5, 0, 0] [3, 4, 9] [0, 1, 5, 6, 7, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, f_3_4⟩
            · exact ⟨by decide, f_4_9⟩
            · exact ⟨by decide, e9⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_8_0⟩
        · refine key M [0, 0, 0, 4, 9, 0, 0, 0, 0, 3] [1, 7, 0, 0, 0, 1, 1, 6, 0, 0] [3, 4, 9] [0, 1, 5, 6, 7, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, f_3_4⟩
            · exact ⟨by decide, f_4_9⟩
            · exact ⟨by decide, e9⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_8_0⟩
        · exfalso; omega
        · refine key M [0, 0, 0, 4, 9, 0, 0, 0, 0, 3] [1, 7, 0, 0, 0, 1, 1, 8, 0, 0] [3, 4, 9] [0, 1, 5, 6, 7, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, f_3_4⟩
            · exact ⟨by decide, f_4_9⟩
            · exact ⟨by decide, e9⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_5_1⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_8_0⟩
        · refine key M [0, 7, 0, 0, 9, 0, 0, 9, 0, 1] [5, 0, 3, 8, 0, 6, 2, 0, 0, 0] [1, 4, 7, 9] [0, 2, 3, 5, 6, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_4_9⟩
            · exact ⟨by decide, e7⟩
            · exact ⟨by decide, f_9_1⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, f_5_6⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, f_8_0⟩
      · refine key M [0, 0, 0, 0, 9, 0, 0, 0, 0, 4] [1, 2, 3, 8, 0, 1, 1, 2, 0, 0] [4, 9] [0, 1, 2, 3, 5, 6, 7, 8] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨by decide, f_4_9⟩
          · exact ⟨by decide, e9⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, f_1_2⟩
          · exact ⟨by decide, f_2_3⟩
          · exact ⟨by decide, f_3_8⟩
          · exact ⟨by decide, f_5_1⟩
          · exact ⟨by decide, f_6_1⟩
          · exact ⟨by decide, f_7_2⟩
          · exact ⟨by decide, f_8_0⟩
      · refine key M [0, 0, 0, 0, 9, 9, 0, 0, 0, 5] [1, 2, 3, 8, 0, 0, 1, 2, 0, 0] [4, 5, 9] [0, 1, 2, 3, 6, 7, 8] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨by decide, f_4_9⟩
          · exact ⟨by decide, e5⟩
          · exact ⟨by decide, e9⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, f_1_2⟩
          · exact ⟨by decide, f_2_3⟩
          · exact ⟨by decide, f_3_8⟩
          · exact ⟨by decide, f_6_1⟩
          · exact ⟨by decide, f_7_2⟩
          · exact ⟨by decide, f_8_0⟩
      · refine key M [1, 7, 0, 4, 0, 0, 0, 3, 0, 0] [0, 0, 9, 0, 0, 6, 2, 0, 0, 6] [0, 1, 3, 4, 7] [2, 5, 6, 9] ?_ ?_ (by decide) (by decide) (by decide)
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨by decide, f_0_1⟩
          · exact ⟨by decide, f_1_7⟩
          · exact ⟨by decide, f_3_4⟩
          · exact ⟨by decide, f_4_0⟩
          · exact ⟨by decide, f_7_3⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨by decide, e2⟩
          · exact ⟨by decide, f_5_6⟩
          · exact ⟨by decide, f_6_2⟩
          · exact ⟨by decide, e9⟩
      · obtain ⟨x1, e1, ha, hb⟩ := extra (M.getD 1 []) 2 7 (h 1 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (h 1 (by norm_num)).2.1 x1 e1
        interval_cases x1
        · refine key M [1, 0, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 0, 6, 2, 2, 0, 7] [0, 1, 4] [2, 5, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, e1⟩
            · exact ⟨by decide, f_4_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_5_6⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, e9⟩
        · exfalso; omega
        · exfalso; omega
        · refine key M [1, 3, 0, 4, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 0, 6, 2, 2, 0, 7] [0, 1, 3, 4] [2, 5, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, e1⟩
            · exact ⟨by decide, f_3_4⟩
            · exact ⟨by decide, f_4_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_5_6⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, e9⟩
        · refine key M [1, 4, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 0, 6, 2, 2, 0, 7] [0, 1, 4] [2, 5, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, e1⟩
            · exact ⟨by decide, f_4_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_5_6⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, e9⟩
        · refine key M [1, 5, 0, 0, 0, 1, 0, 0, 0, 0] [0, 0, 9, 0, 0, 0, 2, 2, 0, 7] [0, 1, 4, 5] [2, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, e1⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, f_5_1⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, e9⟩
        · refine key M [5, 0, 0, 0, 0, 9, 0, 0, 0, 0] [0, 6, 0, 0, 0, 0, 1, 0, 0, 0] [0, 4, 5, 9] [1, 6] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_9_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨by decide, e1⟩
            · exact ⟨by decide, f_6_1⟩
        · exfalso; omega
        · refine key M [1, 8, 0, 0, 0, 0, 0, 0, 0, 0] [0, 0, 9, 0, 0, 6, 2, 2, 0, 7] [0, 1, 4, 8] [2, 5, 6, 7, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, e1⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, f_8_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_5_6⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, e9⟩
        · refine key M [0, 9, 0, 0, 9, 0, 0, 0, 0, 1] [5, 0, 3, 8, 0, 6, 2, 2, 0, 0] [1, 4, 9] [0, 2, 3, 5, 6, 7, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact ⟨by decide, e1⟩
            · exact ⟨by decide, f_4_9⟩
            · exact ⟨by decide, f_9_1⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, f_5_6⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, f_8_0⟩
      · obtain ⟨x8, e8, ha, hb⟩ := extra (M.getD 8 []) 0 4 (h 8 (by norm_num)).2.2
        obtain ⟨hlt, hne⟩ := (h 8 (by norm_num)).2.1 x8 e8
        interval_cases x8
        · exfalso; omega
        · refine key M [5, 0, 0, 0, 0, 9, 0, 0, 0, 0] [0, 2, 3, 8, 0, 0, 1, 2, 1, 0] [0, 4, 5, 9] [1, 2, 3, 6, 7, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_9_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, e8⟩
        · refine key M [5, 0, 0, 0, 0, 9, 0, 0, 0, 0] [0, 2, 3, 8, 0, 0, 1, 2, 2, 0] [0, 4, 5, 9] [1, 2, 3, 6, 7, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_9_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, e8⟩
        · refine key M [5, 0, 0, 0, 0, 9, 0, 0, 0, 0] [0, 2, 3, 8, 0, 0, 1, 2, 3, 0] [0, 4, 5, 9] [1, 2, 3, 6, 7, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_9_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, e8⟩
        · exfalso; omega
        · refine key M [1, 7, 0, 4, 0, 0, 0, 3, 0, 0] [0, 0, 9, 0, 0, 6, 2, 0, 5, 8] [0, 1, 3, 4, 7] [2, 5, 6, 8, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_3_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, f_7_3⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_5_6⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, e8⟩
            · exact ⟨by decide, e9⟩
        · refine key M [5, 0, 0, 0, 0, 9, 0, 0, 0, 0] [0, 2, 3, 8, 0, 0, 1, 2, 6, 0] [0, 4, 5, 9] [1, 2, 3, 6, 7, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_9_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, e8⟩
        · refine key M [5, 0, 0, 0, 0, 9, 0, 0, 0, 0] [0, 2, 3, 8, 0, 0, 1, 2, 7, 0] [0, 4, 5, 9] [1, 2, 3, 6, 7, 8] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_5⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, e5⟩
            · exact ⟨by decide, f_9_0⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_1_2⟩
            · exact ⟨by decide, f_2_3⟩
            · exact ⟨by decide, f_3_8⟩
            · exact ⟨by decide, f_6_1⟩
            · exact ⟨by decide, f_7_2⟩
            · exact ⟨by decide, e8⟩
        · exfalso; omega
        · refine key M [1, 7, 0, 4, 0, 0, 0, 3, 0, 0] [0, 0, 9, 0, 0, 6, 2, 0, 9, 8] [0, 1, 3, 4, 7] [2, 5, 6, 8, 9] ?_ ?_ (by decide) (by decide) (by decide)
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, f_0_1⟩
            · exact ⟨by decide, f_1_7⟩
            · exact ⟨by decide, f_3_4⟩
            · exact ⟨by decide, f_4_0⟩
            · exact ⟨by decide, f_7_3⟩
          · intro v hv
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, e2⟩
            · exact ⟨by decide, f_5_6⟩
            · exact ⟨by decide, f_6_2⟩
            · exact ⟨by decide, e8⟩
            · exact ⟨by decide, e9⟩
      · exfalso; omega
