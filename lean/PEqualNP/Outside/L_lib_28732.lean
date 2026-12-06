import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.IntervalCases

namespace PEqualNP.Outside.L_lib_28732_aux

def AllG (G : ℕ → ℕ → Prop) : List (ℕ × ℕ) → Prop
  | [] => True
  | e :: es => G e.1 e.2 ∧ AllG G es

def MG (M : List (List ℕ)) (x y : ℕ) : Prop := y ∈ M.getD x []

theorem allG_mem {G : ℕ → ℕ → Prop} : ∀ {E : List (ℕ × ℕ)}, AllG G E → ∀ e ∈ E, G e.1 e.2
  | [], _, e, he => by simp at he
  | _ :: es, h, e, he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact h.1
    · exact allG_mem h.2 e he

theorem key {G : ℕ → ℕ → Prop} (S T : List ℕ) (E : List (ℕ × ℕ)) (hE : AllG G E)
    (hS : ∀ x ∈ S, ∃ y ∈ S, (x, y) ∈ E) (hT : ∀ x ∈ T, ∃ y ∈ T, (x, y) ∈ E)
    (h4 : 4 ∈ S) (h5 : 5 ∈ T) (hd : ∀ x ∈ S, x ∉ T) :
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (G (p i) (p (i + 1)) ∧ G (q i) (q (i + 1)))) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hS' : ∀ x, ∃ y, x ∈ S → y ∈ S ∧ (x, y) ∈ E := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨y, hy, hxy⟩ := hS x hx
      exact ⟨y, fun _ => ⟨hy, hxy⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  have hT' : ∀ x, ∃ y, x ∈ T → y ∈ T ∧ (x, y) ∈ E := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨y, hy, hxy⟩ := hT x hx
      exact ⟨y, fun _ => ⟨hy, hxy⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose f hf using hS'
  choose g hg using hT'
  have pS : ∀ i, f^[i] 4 ∈ S := by
    intro i
    induction i with
    | zero => exact h4
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  have qT : ∀ i, g^[i] 5 ∈ T := by
    intro i
    induction i with
    | zero => exact h5
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hg _ ih).1
  refine ⟨fun i => f^[i] 4, fun i => g^[i] 5, rfl, rfl, fun i => ⟨?_, ?_⟩, ?_⟩
  · show G (f^[i] 4) (f^[i + 1] 4)
    rw [Function.iterate_succ_apply']
    exact allG_mem hE _ (hf _ (pS i)).2
  · show G (g^[i] 5) (g^[i + 1] 5)
    rw [Function.iterate_succ_apply']
    exact allG_mem hE _ (hg _ (qT i)).2
  · intro i j h
    have h' : f^[i] 4 = g^[j] 5 := h
    exact hd _ (pS i) (h' ▸ qT j)

def chk (S T : List ℕ) (E : List (ℕ × ℕ)) : Bool :=
  S.all (fun x => S.any (fun y => decide ((x, y) ∈ E))) &&
  T.all (fun x => T.any (fun y => decide ((x, y) ∈ E))) &&
  decide (4 ∈ S) && decide (5 ∈ T) && S.all (fun x => !decide (x ∈ T))

theorem key2 {G : ℕ → ℕ → Prop} (S T : List ℕ) (E : List (ℕ × ℕ)) (hE : AllG G E)
    (hc : chk S T E = true) :
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (G (p i) (p (i + 1)) ∧ G (q i) (q (i + 1)))) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [chk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  exact key S T E hE h1 h2 h3 h4 h5

theorem extra(l : List ℕ) (a b v : ℕ) (hc : 3 ≤ l.toFinset.card)
    (hr : ∀ w ∈ l, w < 10 ∧ w ≠ v) : ∃ x ∈ l, x ≠ a ∧ x ≠ b ∧ x < 10 ∧ x ≠ v := by
  by_contra H
  have hsub : l.toFinset ⊆ {a, b} := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨h1, h2⟩ := hr x hx
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact H ⟨x, hx, hn.1, hn.2, h1, h2⟩
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

end PEqualNP.Outside.L_lib_28732_aux

set_option maxHeartbeats 20000000 in
open PEqualNP.Outside.L_lib_28732_aux in
theorem PEqualNP.Outside.L_lib_28732 : let N : List (List ℕ) := [[1, 5], [2, 7], [3, 4], [4, 8], [0, 9], [1, 6], [1, 2], [2, 3], [0, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  have e0_1 : 1 ∈ M.getD 0 [] := (h 0 (by norm_num)).1 1 (by decide)
  have e0_5 : 5 ∈ M.getD 0 [] := (h 0 (by norm_num)).1 5 (by decide)
  have e1_2 : 2 ∈ M.getD 1 [] := (h 1 (by norm_num)).1 2 (by decide)
  have e1_7 : 7 ∈ M.getD 1 [] := (h 1 (by norm_num)).1 7 (by decide)
  have e2_3 : 3 ∈ M.getD 2 [] := (h 2 (by norm_num)).1 3 (by decide)
  have e2_4 : 4 ∈ M.getD 2 [] := (h 2 (by norm_num)).1 4 (by decide)
  have e3_4 : 4 ∈ M.getD 3 [] := (h 3 (by norm_num)).1 4 (by decide)
  have e3_8 : 8 ∈ M.getD 3 [] := (h 3 (by norm_num)).1 8 (by decide)
  have e4_0 : 0 ∈ M.getD 4 [] := (h 4 (by norm_num)).1 0 (by decide)
  have e4_9 : 9 ∈ M.getD 4 [] := (h 4 (by norm_num)).1 9 (by decide)
  have e5_1 : 1 ∈ M.getD 5 [] := (h 5 (by norm_num)).1 1 (by decide)
  have e5_6 : 6 ∈ M.getD 5 [] := (h 5 (by norm_num)).1 6 (by decide)
  have e6_1 : 1 ∈ M.getD 6 [] := (h 6 (by norm_num)).1 1 (by decide)
  have e6_2 : 2 ∈ M.getD 6 [] := (h 6 (by norm_num)).1 2 (by decide)
  have e7_2 : 2 ∈ M.getD 7 [] := (h 7 (by norm_num)).1 2 (by decide)
  have e7_3 : 3 ∈ M.getD 7 [] := (h 7 (by norm_num)).1 3 (by decide)
  have e8_0 : 0 ∈ M.getD 8 [] := (h 8 (by norm_num)).1 0 (by decide)
  have e8_4 : 4 ∈ M.getD 8 [] := (h 8 (by norm_num)).1 4 (by decide)
  have e9_0 : 0 ∈ M.getD 9 [] := (h 9 (by norm_num)).1 0 (by decide)
  have e9_1 : 1 ∈ M.getD 9 [] := (h 9 (by norm_num)).1 1 (by decide)
  obtain ⟨x0, hx0, _, _, _, _⟩ := extra _ 1 5 0 (h 0 (by norm_num)).2.2 (h 0 (by norm_num)).2.1
  obtain ⟨x1, hx1, _, _, _, _⟩ := extra _ 2 7 1 (h 1 (by norm_num)).2.2 (h 1 (by norm_num)).2.1
  obtain ⟨x2, hx2, _, _, _, _⟩ := extra _ 3 4 2 (h 2 (by norm_num)).2.2 (h 2 (by norm_num)).2.1
  obtain ⟨x3, hx3, _, _, _, _⟩ := extra _ 4 8 3 (h 3 (by norm_num)).2.2 (h 3 (by norm_num)).2.1
  obtain ⟨x4, hx4, _, _, _, _⟩ := extra _ 0 9 4 (h 4 (by norm_num)).2.2 (h 4 (by norm_num)).2.1
  obtain ⟨x5, hx5, _, _, _, _⟩ := extra _ 1 6 5 (h 5 (by norm_num)).2.2 (h 5 (by norm_num)).2.1
  obtain ⟨x6, hx6, _, _, _, _⟩ := extra _ 1 2 6 (h 6 (by norm_num)).2.2 (h 6 (by norm_num)).2.1
  obtain ⟨x7, hx7, _, _, _, _⟩ := extra _ 2 3 7 (h 7 (by norm_num)).2.2 (h 7 (by norm_num)).2.1
  obtain ⟨x8, hx8, _, _, _, _⟩ := extra _ 0 4 8 (h 8 (by norm_num)).2.2 (h 8 (by norm_num)).2.1
  obtain ⟨x9, hx9, _, _, _, _⟩ := extra _ 0 1 9 (h 9 (by norm_num)).2.2 (h 9 (by norm_num)).2.1
  clear h
  show ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 5 ∧ (∀ i : ℕ, (MG M (p i) (p (i + 1)) ∧ MG M (q i) (q (i + 1)))) ∧ (∀ i j : ℕ, p i ≠ q j)
  rcases (show x6 = 0 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key2 [4, 9, 1, 2, 3] [5, 6, 0] [(4, 9), (9, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, e1_2, e2_3, e3_4, e5_6, hx6, e0_5, trivial⟩) (by decide +kernel)
  · exact key2 [4, 9, 1, 2] [5, 6, 3, 8, 0] [(4, 9), (9, 1), (1, 2), (2, 4), (5, 6), (6, 3), (3, 8), (8, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, e1_2, e2_4, e5_6, hx6, e3_8, e8_0, e0_5, trivial⟩) (by decide +kernel)
  · rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact key2 [4, 9, 1, 7, 3] [5, 6, 2, 0] [(4, 9), (9, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, e0_5, trivial⟩) (by decide +kernel)
    · rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 6 ∨ x0 = 7 ∨ x0 = 8 ∨ x0 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases (show x8 = 1 ∨ x8 = 2 ∨ x8 = 3 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key2 [4, 0, 2] [5, 1, 7, 3, 8] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
        · rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key2 [4, 0, 1, 7] [5, 6, 2, 3, 8] [(4, 0), (0, 1), (1, 7), (7, 0), (5, 6), (6, 2), (2, 3), (3, 8), (8, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e5_6, e6_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 1, 7] [5, 6, 2, 3, 8] [(4, 0), (0, 1), (1, 7), (7, 1), (5, 6), (6, 2), (2, 3), (3, 8), (8, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e5_6, e6_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 1, 7] [5, 6, 2, 3, 8] [(4, 0), (0, 1), (1, 7), (7, 4), (5, 6), (6, 2), (2, 3), (3, 8), (8, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e5_6, e6_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 2, 3] [5, 1, 7] [(4, 0), (0, 2), (2, 3), (3, 4), (5, 1), (1, 7), (7, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_3, e3_4, e5_1, e1_7, hx7, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 2, 3] [5, 1, 7, 6] [(4, 0), (0, 2), (2, 3), (3, 4), (5, 1), (1, 7), (7, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_3, e3_4, e5_1, e1_7, hx7, e6_1, trivial⟩) (by decide +kernel)
          · rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key2 [4, 9, 1, 7, 8] [5, 6, 2, 3, 0] [(4, 9), (9, 1), (1, 7), (7, 8), (8, 4), (5, 6), (6, 2), (2, 3), (3, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, e1_7, hx7, e8_4, e5_6, e6_2, e2_3, hx3, e0_5, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 2] [5, 1, 7, 3] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, hx3, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 7, 8] [5, 6, 2, 3] [(4, 0), (0, 1), (1, 7), (7, 8), (8, 0), (5, 6), (6, 2), (2, 3), (3, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e8_0, e5_6, e6_2, e2_3, hx3, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 7, 8] [5, 6, 2, 3] [(4, 0), (0, 1), (1, 7), (7, 8), (8, 0), (5, 6), (6, 2), (2, 3), (3, 5)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e8_0, e5_6, e6_2, e2_3, hx3, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 7, 8] [5, 6, 2, 3] [(4, 0), (0, 1), (1, 7), (7, 8), (8, 0), (5, 6), (6, 2), (2, 3), (3, 6)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e8_0, e5_6, e6_2, e2_3, hx3, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 2] [5, 1, 7, 3] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 7)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, hx3, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 2] [5, 1, 7, 3, 9] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 9), (9, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, hx3, e9_1, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 1, 7, 9] [5, 6, 2, 3, 8] [(4, 0), (0, 1), (1, 7), (7, 9), (9, 0), (5, 6), (6, 2), (2, 3), (3, 8), (8, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e9_0, e5_6, e6_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 2] [5, 1, 7, 3, 8] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 3)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 2] [5, 1, 7, 3, 8] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 2] [5, 1, 7, 3, 8, 6] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, e6_1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 2] [5, 1, 7, 3, 8] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 7)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 2] [5, 1, 7, 3, 8, 9] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 9), (9, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, e9_1, trivial⟩) (by decide +kernel)
      · exact key2 [4, 0, 3] [5, 1, 2] [(4, 0), (0, 3), (3, 4), (5, 1), (1, 2), (2, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e3_4, e5_1, e1_2, hx2, trivial⟩) (by decide +kernel)
      · exact key2 [4, 0] [5, 1, 2] [(4, 0), (0, 4), (5, 1), (1, 2), (2, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e5_1, e1_2, hx2, trivial⟩) (by decide +kernel)
      · exact key2 [4, 0, 6] [5, 1, 2] [(4, 0), (0, 6), (6, 4), (5, 1), (1, 2), (2, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, hx6, e5_1, e1_2, hx2, trivial⟩) (by decide +kernel)
      · exact key2 [4, 0, 7, 3] [5, 1, 2] [(4, 0), (0, 7), (7, 3), (3, 4), (5, 1), (1, 2), (2, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e7_3, e3_4, e5_1, e1_2, hx2, trivial⟩) (by decide +kernel)
      · exact key2 [4, 0, 8] [5, 1, 2] [(4, 0), (0, 8), (8, 0), (5, 1), (1, 2), (2, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e8_0, e5_1, e1_2, hx2, trivial⟩) (by decide +kernel)
      · exact key2 [4, 0, 9] [5, 1, 2] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, hx2, trivial⟩) (by decide +kernel)
    · exact key2 [4, 0, 1, 7, 3] [5, 6, 2] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 5)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, trivial⟩) (by decide +kernel)
    · exact key2 [4, 0, 1, 7, 3] [5, 6, 2] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 6)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, trivial⟩) (by decide +kernel)
    · rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 6 ∨ x0 = 7 ∨ x0 = 8 ∨ x0 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key2 [4, 0, 1] [5, 6, 2, 7] [(4, 0), (0, 1), (1, 0), (5, 6), (6, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e5_6, e6_2, hx2, e7_2, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 1, 3] [5, 6, 2, 7] [(4, 0), (0, 1), (1, 3), (3, 4), (5, 6), (6, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e3_4, e5_6, e6_2, hx2, e7_2, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 1] [5, 6, 2, 7] [(4, 0), (0, 1), (1, 4), (5, 6), (6, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e5_6, e6_2, hx2, e7_2, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 2, 3] [5, 1] [(4, 0), (0, 2), (2, 3), (3, 4), (5, 1), (1, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_3, e3_4, e5_1, hx1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 2, 3] [5, 1, 6] [(4, 0), (0, 2), (2, 3), (3, 4), (5, 1), (1, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_3, e3_4, e5_1, hx1, e6_1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 1, 8] [5, 6, 2, 7] [(4, 0), (0, 1), (1, 8), (8, 0), (5, 6), (6, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e8_0, e5_6, e6_2, hx2, e7_2, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 1, 9] [5, 6, 2, 7] [(4, 0), (0, 1), (1, 9), (9, 0), (5, 6), (6, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e9_0, e5_6, e6_2, hx2, e7_2, trivial⟩) (by decide +kernel)
      · exact key2 [4, 0, 3] [5, 1, 2, 7] [(4, 0), (0, 3), (3, 4), (5, 1), (1, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, hx0, e3_4, e5_1, e1_2, hx2, e7_2, trivial⟩) (by decide +kernel)
      · exact key2 [4, 0] [5, 1, 2, 7] [(4, 0), (0, 4), (5, 1), (1, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, hx0, e5_1, e1_2, hx2, e7_2, trivial⟩) (by decide +kernel)
      · exact key2 [4, 0, 6] [5, 1, 2, 7] [(4, 0), (0, 6), (6, 4), (5, 1), (1, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, hx0, hx6, e5_1, e1_2, hx2, e7_2, trivial⟩) (by decide +kernel)
      · rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key2 [4, 0, 1] [5, 6, 2, 7] [(4, 0), (0, 1), (1, 0), (5, 6), (6, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e5_6, e6_2, hx2, e7_2, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 1, 3] [5, 6, 2, 7] [(4, 0), (0, 1), (1, 3), (3, 4), (5, 6), (6, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e3_4, e5_6, e6_2, hx2, e7_2, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 1] [5, 6, 2, 7] [(4, 0), (0, 1), (1, 4), (5, 6), (6, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e5_6, e6_2, hx2, e7_2, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 7, 2, 3] [5, 1] [(4, 0), (0, 7), (7, 2), (2, 3), (3, 4), (5, 1), (1, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e7_2, e2_3, e3_4, e5_1, hx1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 7, 2, 3] [5, 1, 6] [(4, 0), (0, 7), (7, 2), (2, 3), (3, 4), (5, 1), (1, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e7_2, e2_3, e3_4, e5_1, hx1, e6_1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 1, 8] [5, 6, 2, 7] [(4, 0), (0, 1), (1, 8), (8, 0), (5, 6), (6, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e8_0, e5_6, e6_2, hx2, e7_2, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 1, 9] [5, 6, 2, 7] [(4, 0), (0, 1), (1, 9), (9, 0), (5, 6), (6, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e9_0, e5_6, e6_2, hx2, e7_2, trivial⟩) (by decide +kernel)
      · exact key2 [4, 0, 8] [5, 1, 2, 7] [(4, 0), (0, 8), (8, 0), (5, 1), (1, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, hx0, e8_0, e5_1, e1_2, hx2, e7_2, trivial⟩) (by decide +kernel)
      · exact key2 [4, 0, 9] [5, 1, 2, 7] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, hx2, e7_2, trivial⟩) (by decide +kernel)
    · exact key2 [4, 9, 1, 7, 3] [5, 6, 2, 8, 0] [(4, 9), (9, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 8), (8, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, e8_0, e0_5, trivial⟩) (by decide +kernel)
    · rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact key2 [4, 1, 7, 3] [5, 6, 2, 9, 0] [(4, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 0), (0, 5)] (by simp only [AllG]; exact ⟨hx4, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, e9_0, e0_5, trivial⟩) (by decide +kernel)
      · exact key2 [4, 2] [5, 1, 7, 3, 8, 0] [(4, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 0), (0, 1)] (by simp only [AllG]; exact ⟨hx4, e2_4, e5_1, e1_7, e7_3, e3_8, e8_0, e0_1, trivial⟩) (by decide +kernel)
      · exact key2 [4, 3] [5, 1, 2, 9, 0] [(4, 3), (3, 4), (5, 1), (1, 2), (2, 9), (9, 0), (0, 1)] (by simp only [AllG]; exact ⟨hx4, e3_4, e5_1, e1_2, hx2, e9_0, e0_1, trivial⟩) (by decide +kernel)
      · rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 6 ∨ x0 = 7 ∨ x0 = 8 ∨ x0 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases (show x8 = 1 ∨ x8 = 2 ∨ x8 = 3 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key2 [4, 0, 2] [5, 1, 7, 3, 8] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key2 [4, 0, 1, 7] [5, 6, 2, 3, 8] [(4, 0), (0, 1), (1, 7), (7, 0), (5, 6), (6, 2), (2, 3), (3, 8), (8, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e5_6, e6_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 7] [5, 6, 2, 3, 8] [(4, 0), (0, 1), (1, 7), (7, 1), (5, 6), (6, 2), (2, 3), (3, 8), (8, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e5_6, e6_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 7] [5, 6, 2, 3, 8] [(4, 0), (0, 1), (1, 7), (7, 4), (5, 6), (6, 2), (2, 3), (3, 8), (8, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e5_6, e6_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 2, 3] [5, 1, 7] [(4, 0), (0, 2), (2, 3), (3, 4), (5, 1), (1, 7), (7, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_3, e3_4, e5_1, e1_7, hx7, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 2, 3] [5, 1, 7, 6] [(4, 0), (0, 2), (2, 3), (3, 4), (5, 1), (1, 7), (7, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_3, e3_4, e5_1, e1_7, hx7, e6_1, trivial⟩) (by decide +kernel)
            · rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key2 [4, 9, 1, 7, 8] [5, 6, 2, 3, 0] [(4, 9), (9, 1), (1, 7), (7, 8), (8, 4), (5, 6), (6, 2), (2, 3), (3, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, e1_7, hx7, e8_4, e5_6, e6_2, e2_3, hx3, e0_5, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 2] [5, 1, 7, 3] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, hx3, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 1, 7, 8] [5, 6, 2, 3] [(4, 0), (0, 1), (1, 7), (7, 8), (8, 0), (5, 6), (6, 2), (2, 3), (3, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e8_0, e5_6, e6_2, e2_3, hx3, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 1, 7, 8] [5, 6, 2, 3] [(4, 0), (0, 1), (1, 7), (7, 8), (8, 0), (5, 6), (6, 2), (2, 3), (3, 5)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e8_0, e5_6, e6_2, e2_3, hx3, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 1, 7, 8] [5, 6, 2, 3] [(4, 0), (0, 1), (1, 7), (7, 8), (8, 0), (5, 6), (6, 2), (2, 3), (3, 6)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e8_0, e5_6, e6_2, e2_3, hx3, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 2] [5, 1, 7, 3] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 7)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, hx3, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 2] [5, 1, 7, 3, 9] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 9), (9, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, hx3, e9_1, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 7, 9] [5, 6, 2, 3, 8] [(4, 0), (0, 1), (1, 7), (7, 9), (9, 0), (5, 6), (6, 2), (2, 3), (3, 8), (8, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e9_0, e5_6, e6_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 2] [5, 1, 7, 3, 8] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 3)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 2] [5, 1, 7, 3, 8] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 2] [5, 1, 7, 3, 8, 6] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, e6_1, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 2] [5, 1, 7, 3, 8] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 7)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 2] [5, 1, 7, 3, 8, 9] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 9), (9, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, e9_1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 3] [5, 1, 2, 9] [(4, 0), (0, 3), (3, 4), (5, 1), (1, 2), (2, 9), (9, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e3_4, e5_1, e1_2, hx2, e9_1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0] [5, 1, 2, 9] [(4, 0), (0, 4), (5, 1), (1, 2), (2, 9), (9, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e5_1, e1_2, hx2, e9_1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 6] [5, 1, 2, 9] [(4, 0), (0, 6), (6, 4), (5, 1), (1, 2), (2, 9), (9, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, hx6, e5_1, e1_2, hx2, e9_1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 7, 3] [5, 1, 2, 9] [(4, 0), (0, 7), (7, 3), (3, 4), (5, 1), (1, 2), (2, 9), (9, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e7_3, e3_4, e5_1, e1_2, hx2, e9_1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 8] [5, 1, 2, 9] [(4, 0), (0, 8), (8, 0), (5, 1), (1, 2), (2, 9), (9, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e8_0, e5_1, e1_2, hx2, e9_1, trivial⟩) (by decide +kernel)
        · rcases (show x8 = 1 ∨ x8 = 2 ∨ x8 = 3 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key2 [4, 0, 9] [5, 1, 2, 3, 8] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 8), (8, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 9] [5, 1, 2, 3, 8] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 8), (8, 2)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 9] [5, 1, 2, 3, 8] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 8), (8, 3)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 9] [5, 1, 2, 3, 8] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 8), (8, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 9] [5, 1, 2, 3, 8, 6] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 8), (8, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, e3_8, hx8, e6_1, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 9] [5, 1, 2, 3, 8, 7] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 8), (8, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, e3_8, hx8, e7_2, trivial⟩) (by decide +kernel)
          · rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rcases (show x9 = 2 ∨ x9 = 3 ∨ x9 = 4 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key2 [4, 0, 1, 7, 3] [5, 6, 2, 9] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, hx9, trivial⟩) (by decide +kernel)
                · exact key2 [4, 0, 1, 7] [5, 6, 2, 3, 8, 9] [(4, 0), (0, 1), (1, 7), (7, 0), (5, 6), (6, 2), (2, 3), (3, 8), (8, 9), (9, 3)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e5_6, e6_2, e2_3, e3_8, hx8, hx9, trivial⟩) (by decide +kernel)
                · exact key2 [4, 9] [5, 1, 2, 3, 8, 0] [(4, 9), (9, 4), (5, 1), (1, 2), (2, 3), (3, 8), (8, 0), (0, 1)] (by simp only [AllG]; exact ⟨e4_9, hx9, e5_1, e1_2, e2_3, e3_8, e8_0, e0_1, trivial⟩) (by decide +kernel)
                · exact key2 [4, 0, 1, 7, 3] [5, 6, 2, 9] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 5)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, hx9, trivial⟩) (by decide +kernel)
                · exact key2 [4, 0, 1, 7, 3] [5, 6, 2, 9] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 6)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, hx9, trivial⟩) (by decide +kernel)
                · rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key2 [4, 0, 1] [5, 6, 2, 3, 8, 9, 7] [(4, 0), (0, 1), (1, 0), (5, 6), (6, 2), (2, 3), (3, 8), (8, 9), (9, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e5_6, e6_2, e2_3, e3_8, hx8, hx9, e7_2, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 0, 1, 3] [5, 6, 2, 9, 7] [(4, 0), (0, 1), (1, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e3_4, e5_6, e6_2, hx2, hx9, e7_2, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 0, 1] [5, 6, 2, 3, 8, 9, 7] [(4, 0), (0, 1), (1, 4), (5, 6), (6, 2), (2, 3), (3, 8), (8, 9), (9, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e5_6, e6_2, e2_3, e3_8, hx8, hx9, e7_2, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 0, 9] [5, 1] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, hx1, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 0, 9] [5, 1, 6] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, hx1, e6_1, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 0, 1, 8] [5, 6, 2, 9, 7] [(4, 0), (0, 1), (1, 8), (8, 0), (5, 6), (6, 2), (2, 9), (9, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e8_0, e5_6, e6_2, hx2, hx9, e7_2, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 9, 1] [5, 6, 2, 3, 8, 0] [(4, 9), (9, 1), (1, 9), (5, 6), (6, 2), (2, 3), (3, 8), (8, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, hx1, e5_6, e6_2, e2_3, e3_8, e8_0, e0_5, trivial⟩) (by decide +kernel)
                · exact key2 [4, 0, 1, 7, 3] [5, 6, 2, 9, 8] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 8), (8, 9)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, hx9, hx8, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 9] [5, 1, 7] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 7), (7, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_7, hx7, trivial⟩) (by decide +kernel)
              · exact key2 [4, 9, 1, 7] [5, 6, 2, 3, 8, 0] [(4, 9), (9, 1), (1, 7), (7, 4), (5, 6), (6, 2), (2, 3), (3, 8), (8, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, e1_7, hx7, e5_6, e6_2, e2_3, e3_8, e8_0, e0_5, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 9] [5, 1, 7] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 7), (7, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_7, hx7, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 9] [5, 1, 7, 6] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 7), (7, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_7, hx7, e6_1, trivial⟩) (by decide +kernel)
              · exact key2 [4, 9, 1, 7, 8] [5, 6, 2, 3, 0] [(4, 9), (9, 1), (1, 7), (7, 8), (8, 4), (5, 6), (6, 2), (2, 3), (3, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, e1_7, hx7, e8_4, e5_6, e6_2, e2_3, hx3, e0_5, trivial⟩) (by decide +kernel)
              · exact key2 [4, 9, 1, 7] [5, 6, 2, 3, 8, 0] [(4, 9), (9, 1), (1, 7), (7, 9), (5, 6), (6, 2), (2, 3), (3, 8), (8, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, e1_7, hx7, e5_6, e6_2, e2_3, e3_8, e8_0, e0_5, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 9] [5, 1, 2, 3] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, hx3, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 9] [5, 1, 2, 3] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 2)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, hx3, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 9] [5, 1, 2, 3] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, hx3, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 9] [5, 1, 2, 3, 6] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, hx3, e6_1, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 9] [5, 1, 2, 3, 7] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, hx3, e7_2, trivial⟩) (by decide +kernel)
            · rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rcases (show x9 = 2 ∨ x9 = 3 ∨ x9 = 4 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key2 [4, 0, 1, 7, 3] [5, 6, 2, 9] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, hx9, trivial⟩) (by decide +kernel)
                · exact key2 [4, 0, 1, 7] [5, 6, 2, 3, 8, 9] [(4, 0), (0, 1), (1, 7), (7, 0), (5, 6), (6, 2), (2, 3), (3, 8), (8, 9), (9, 3)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e5_6, e6_2, e2_3, e3_8, hx8, hx9, trivial⟩) (by decide +kernel)
                · exact key2 [4, 9] [5, 1, 2, 3, 8, 0] [(4, 9), (9, 4), (5, 1), (1, 2), (2, 3), (3, 8), (8, 0), (0, 1)] (by simp only [AllG]; exact ⟨e4_9, hx9, e5_1, e1_2, e2_3, e3_8, e8_0, e0_1, trivial⟩) (by decide +kernel)
                · exact key2 [4, 0, 1, 7, 3] [5, 6, 2, 9] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 5)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, hx9, trivial⟩) (by decide +kernel)
                · exact key2 [4, 0, 1, 7, 3] [5, 6, 2, 9] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 6)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, hx9, trivial⟩) (by decide +kernel)
                · rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key2 [4, 0, 1] [5, 6, 2, 3, 8, 9, 7] [(4, 0), (0, 1), (1, 0), (5, 6), (6, 2), (2, 3), (3, 8), (8, 9), (9, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e5_6, e6_2, e2_3, e3_8, hx8, hx9, e7_2, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 0, 1, 3] [5, 6, 2, 9, 7] [(4, 0), (0, 1), (1, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e3_4, e5_6, e6_2, hx2, hx9, e7_2, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 0, 1] [5, 6, 2, 3, 8, 9, 7] [(4, 0), (0, 1), (1, 4), (5, 6), (6, 2), (2, 3), (3, 8), (8, 9), (9, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e5_6, e6_2, e2_3, e3_8, hx8, hx9, e7_2, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 0, 9] [5, 1] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, hx1, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 0, 9] [5, 1, 6] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, hx1, e6_1, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 0, 1, 8] [5, 6, 2, 3, 9, 7] [(4, 0), (0, 1), (1, 8), (8, 0), (5, 6), (6, 2), (2, 3), (3, 9), (9, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e8_0, e5_6, e6_2, e2_3, hx3, hx9, e7_2, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 9, 1] [5, 6, 2, 3, 8, 0] [(4, 9), (9, 1), (1, 9), (5, 6), (6, 2), (2, 3), (3, 8), (8, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, hx1, e5_6, e6_2, e2_3, e3_8, e8_0, e0_5, trivial⟩) (by decide +kernel)
                · exact key2 [4, 0, 1, 7, 3] [5, 6, 2, 9, 8] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 8), (8, 9)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, hx9, hx8, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 9] [5, 1, 7] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 7), (7, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_7, hx7, trivial⟩) (by decide +kernel)
              · exact key2 [4, 9, 1, 7] [5, 6, 2, 3, 8, 0] [(4, 9), (9, 1), (1, 7), (7, 4), (5, 6), (6, 2), (2, 3), (3, 8), (8, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, e1_7, hx7, e5_6, e6_2, e2_3, e3_8, e8_0, e0_5, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 9] [5, 1, 7] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 7), (7, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_7, hx7, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 9] [5, 1, 7, 6] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 7), (7, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_7, hx7, e6_1, trivial⟩) (by decide +kernel)
              · rcases (show x9 = 2 ∨ x9 = 3 ∨ x9 = 4 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact key2 [4, 0, 1, 7, 3] [5, 6, 2, 9] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, hx9, trivial⟩) (by decide +kernel)
                · exact key2 [4, 0, 1, 7, 8] [5, 6, 2, 3, 9] [(4, 0), (0, 1), (1, 7), (7, 8), (8, 0), (5, 6), (6, 2), (2, 3), (3, 9), (9, 3)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e8_0, e5_6, e6_2, e2_3, hx3, hx9, trivial⟩) (by decide +kernel)
                · exact key2 [4, 9] [5, 1, 2, 3, 8, 0] [(4, 9), (9, 4), (5, 1), (1, 2), (2, 3), (3, 8), (8, 0), (0, 1)] (by simp only [AllG]; exact ⟨e4_9, hx9, e5_1, e1_2, e2_3, e3_8, e8_0, e0_1, trivial⟩) (by decide +kernel)
                · exact key2 [4, 0, 1, 7, 3] [5, 6, 2, 9] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 5)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, hx9, trivial⟩) (by decide +kernel)
                · exact key2 [4, 0, 1, 7, 3] [5, 6, 2, 9] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 6)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, hx9, trivial⟩) (by decide +kernel)
                · rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact key2 [4, 0, 1] [5, 6, 2, 3, 8, 9, 7] [(4, 0), (0, 1), (1, 0), (5, 6), (6, 2), (2, 3), (3, 8), (8, 9), (9, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e5_6, e6_2, e2_3, e3_8, hx8, hx9, e7_2, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 0, 1, 3] [5, 6, 2, 9, 7] [(4, 0), (0, 1), (1, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e3_4, e5_6, e6_2, hx2, hx9, e7_2, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 0, 1] [5, 6, 2, 3, 8, 9, 7] [(4, 0), (0, 1), (1, 4), (5, 6), (6, 2), (2, 3), (3, 8), (8, 9), (9, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e5_6, e6_2, e2_3, e3_8, hx8, hx9, e7_2, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 0, 9] [5, 1] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, hx1, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 0, 9] [5, 1, 6] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, hx1, e6_1, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 0, 1, 8] [5, 6, 2, 3, 9, 7] [(4, 0), (0, 1), (1, 8), (8, 0), (5, 6), (6, 2), (2, 3), (3, 9), (9, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e8_0, e5_6, e6_2, e2_3, hx3, hx9, e7_2, trivial⟩) (by decide +kernel)
                  · exact key2 [4, 9, 1] [5, 6, 2, 3, 8, 0] [(4, 9), (9, 1), (1, 9), (5, 6), (6, 2), (2, 3), (3, 8), (8, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, hx1, e5_6, e6_2, e2_3, e3_8, e8_0, e0_5, trivial⟩) (by decide +kernel)
                · exact key2 [4, 0, 1, 7, 3] [5, 6, 2, 9, 8] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 8), (8, 9)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, hx9, hx8, trivial⟩) (by decide +kernel)
              · exact key2 [4, 9, 1, 7] [5, 6, 2, 3, 8, 0] [(4, 9), (9, 1), (1, 7), (7, 9), (5, 6), (6, 2), (2, 3), (3, 8), (8, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, e1_7, hx7, e5_6, e6_2, e2_3, e3_8, e8_0, e0_5, trivial⟩) (by decide +kernel)
      · exact key2 [4, 6, 2] [5, 1, 7, 3, 8, 0] [(4, 6), (6, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 0), (0, 1)] (by simp only [AllG]; exact ⟨hx4, e6_2, e2_4, e5_1, e1_7, e7_3, e3_8, e8_0, e0_1, trivial⟩) (by decide +kernel)
      · exact key2 [4, 7, 3] [5, 1, 2, 9, 0] [(4, 7), (7, 3), (3, 4), (5, 1), (1, 2), (2, 9), (9, 0), (0, 1)] (by simp only [AllG]; exact ⟨hx4, e7_3, e3_4, e5_1, e1_2, hx2, e9_0, e0_1, trivial⟩) (by decide +kernel)
      · exact key2 [4, 8] [5, 1, 2, 9, 0] [(4, 8), (8, 4), (5, 1), (1, 2), (2, 9), (9, 0), (0, 1)] (by simp only [AllG]; exact ⟨hx4, e8_4, e5_1, e1_2, hx2, e9_0, e0_1, trivial⟩) (by decide +kernel)
  · exact key2 [4, 0, 1, 2, 3] [5, 6] [(4, 0), (0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 5)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_2, e2_3, e3_4, e5_6, hx6, trivial⟩) (by decide +kernel)
  · exact key2 [4, 9, 1, 2] [5, 6, 7, 3, 8, 0] [(4, 9), (9, 1), (1, 2), (2, 4), (5, 6), (6, 7), (7, 3), (3, 8), (8, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, e1_2, e2_4, e5_6, hx6, e7_3, e3_8, e8_0, e0_5, trivial⟩) (by decide +kernel)
  · exact key2 [4, 9, 1, 2, 3] [5, 6, 8, 0] [(4, 9), (9, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 8), (8, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, e1_2, e2_3, e3_4, e5_6, hx6, e8_0, e0_5, trivial⟩) (by decide +kernel)
  · rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact key2 [4, 1, 2, 3] [5, 6, 9, 0] [(4, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 9), (9, 0), (0, 5)] (by simp only [AllG]; exact ⟨hx4, e1_2, e2_3, e3_4, e5_6, hx6, e9_0, e0_5, trivial⟩) (by decide +kernel)
    · exact key2 [4, 2, 3] [5, 6, 9, 0] [(4, 2), (2, 3), (3, 4), (5, 6), (6, 9), (9, 0), (0, 5)] (by simp only [AllG]; exact ⟨hx4, e2_3, e3_4, e5_6, hx6, e9_0, e0_5, trivial⟩) (by decide +kernel)
    · exact key2 [4, 3] [5, 6, 9, 0] [(4, 3), (3, 4), (5, 6), (6, 9), (9, 0), (0, 5)] (by simp only [AllG]; exact ⟨hx4, e3_4, e5_6, hx6, e9_0, e0_5, trivial⟩) (by decide +kernel)
    · rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact key2 [4, 9, 1, 7, 3] [5, 6, 2, 0] [(4, 9), (9, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, e0_5, trivial⟩) (by decide +kernel)
      · rcases (show x9 = 2 ∨ x9 = 3 ∨ x9 = 4 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key2 [4, 9, 2] [5, 1, 7, 3, 8, 0] [(4, 9), (9, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 0), (0, 1)] (by simp only [AllG]; exact ⟨e4_9, hx9, e2_4, e5_1, e1_7, e7_3, e3_8, e8_0, e0_1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 9, 3] [5, 1, 2] [(4, 9), (9, 3), (3, 4), (5, 1), (1, 2), (2, 1)] (by simp only [AllG]; exact ⟨e4_9, hx9, e3_4, e5_1, e1_2, hx2, trivial⟩) (by decide +kernel)
        · exact key2 [4, 9] [5, 1, 2, 3, 8, 0] [(4, 9), (9, 4), (5, 1), (1, 2), (2, 3), (3, 8), (8, 0), (0, 1)] (by simp only [AllG]; exact ⟨e4_9, hx9, e5_1, e1_2, e2_3, e3_8, e8_0, e0_1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 1, 2, 3] [5, 6, 9] [(4, 0), (0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 9), (9, 5)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_2, e2_3, e3_4, e5_6, hx6, hx9, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 1, 2, 3] [5, 6, 9] [(4, 0), (0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 9), (9, 6)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_2, e2_3, e3_4, e5_6, hx6, hx9, trivial⟩) (by decide +kernel)
        · exact key2 [4, 9, 7, 3] [5, 1, 2] [(4, 9), (9, 7), (7, 3), (3, 4), (5, 1), (1, 2), (2, 1)] (by simp only [AllG]; exact ⟨e4_9, hx9, e7_3, e3_4, e5_1, e1_2, hx2, trivial⟩) (by decide +kernel)
        · exact key2 [4, 9, 8] [5, 1, 2] [(4, 9), (9, 8), (8, 4), (5, 1), (1, 2), (2, 1)] (by simp only [AllG]; exact ⟨e4_9, hx9, e8_4, e5_1, e1_2, hx2, trivial⟩) (by decide +kernel)
      · exact key2 [4, 0, 1, 7, 3] [5, 6, 2] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 5)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, trivial⟩) (by decide +kernel)
      · exact key2 [4, 0, 1, 7, 3] [5, 6, 2] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 6)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, trivial⟩) (by decide +kernel)
      · rcases (show x9 = 2 ∨ x9 = 3 ∨ x9 = 4 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact key2 [4, 9, 2] [5, 1, 7, 3, 8, 0] [(4, 9), (9, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 0), (0, 1)] (by simp only [AllG]; exact ⟨e4_9, hx9, e2_4, e5_1, e1_7, e7_3, e3_8, e8_0, e0_1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 9, 3] [5, 1, 2, 7] [(4, 9), (9, 3), (3, 4), (5, 1), (1, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_9, hx9, e3_4, e5_1, e1_2, hx2, e7_2, trivial⟩) (by decide +kernel)
        · exact key2 [4, 9] [5, 1, 2, 3, 8, 0] [(4, 9), (9, 4), (5, 1), (1, 2), (2, 3), (3, 8), (8, 0), (0, 1)] (by simp only [AllG]; exact ⟨e4_9, hx9, e5_1, e1_2, e2_3, e3_8, e8_0, e0_1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 1, 2, 3] [5, 6, 9] [(4, 0), (0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 9), (9, 5)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_2, e2_3, e3_4, e5_6, hx6, hx9, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 1, 2, 3] [5, 6, 9] [(4, 0), (0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 9), (9, 6)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_2, e2_3, e3_4, e5_6, hx6, hx9, trivial⟩) (by decide +kernel)
        · rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key2 [4, 0, 1] [5, 6, 2, 7] [(4, 0), (0, 1), (1, 0), (5, 6), (6, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e5_6, e6_2, hx2, e7_2, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 1, 3] [5, 6, 2, 7] [(4, 0), (0, 1), (1, 3), (3, 4), (5, 6), (6, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e3_4, e5_6, e6_2, hx2, e7_2, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 1] [5, 6, 2, 7] [(4, 0), (0, 1), (1, 4), (5, 6), (6, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e5_6, e6_2, hx2, e7_2, trivial⟩) (by decide +kernel)
          · exact key2 [4, 9, 7, 2, 3] [5, 1] [(4, 9), (9, 7), (7, 2), (2, 3), (3, 4), (5, 1), (1, 5)] (by simp only [AllG]; exact ⟨e4_9, hx9, e7_2, e2_3, e3_4, e5_1, hx1, trivial⟩) (by decide +kernel)
          · exact key2 [4, 9, 7, 2, 3] [5, 1, 6] [(4, 9), (9, 7), (7, 2), (2, 3), (3, 4), (5, 1), (1, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_9, hx9, e7_2, e2_3, e3_4, e5_1, hx1, e6_1, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 1, 8] [5, 6, 2, 7] [(4, 0), (0, 1), (1, 8), (8, 0), (5, 6), (6, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e8_0, e5_6, e6_2, hx2, e7_2, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 1, 9] [5, 6, 2, 7] [(4, 0), (0, 1), (1, 9), (9, 0), (5, 6), (6, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, hx1, e9_0, e5_6, e6_2, hx2, e7_2, trivial⟩) (by decide +kernel)
        · exact key2 [4, 9, 8] [5, 1, 2, 7] [(4, 9), (9, 8), (8, 4), (5, 1), (1, 2), (2, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_9, hx9, e8_4, e5_1, e1_2, hx2, e7_2, trivial⟩) (by decide +kernel)
      · exact key2 [4, 9, 1, 7, 3] [5, 6, 2, 8, 0] [(4, 9), (9, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 8), (8, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, e8_0, e0_5, trivial⟩) (by decide +kernel)
      · rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 6 ∨ x0 = 7 ∨ x0 = 8 ∨ x0 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases (show x8 = 1 ∨ x8 = 2 ∨ x8 = 3 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key2 [4, 0, 2] [5, 1, 7, 3, 8] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key2 [4, 0, 1, 7] [5, 6, 2, 3, 8] [(4, 0), (0, 1), (1, 7), (7, 0), (5, 6), (6, 2), (2, 3), (3, 8), (8, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e5_6, e6_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 7] [5, 6, 2, 3, 8] [(4, 0), (0, 1), (1, 7), (7, 1), (5, 6), (6, 2), (2, 3), (3, 8), (8, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e5_6, e6_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 7] [5, 6, 2, 3, 8] [(4, 0), (0, 1), (1, 7), (7, 4), (5, 6), (6, 2), (2, 3), (3, 8), (8, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e5_6, e6_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 2, 3] [5, 1, 7] [(4, 0), (0, 2), (2, 3), (3, 4), (5, 1), (1, 7), (7, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_3, e3_4, e5_1, e1_7, hx7, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 2, 3] [5, 1, 7, 6] [(4, 0), (0, 2), (2, 3), (3, 4), (5, 1), (1, 7), (7, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_3, e3_4, e5_1, e1_7, hx7, e6_1, trivial⟩) (by decide +kernel)
            · rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact key2 [4, 9, 1, 7, 8] [5, 6, 2, 3, 0] [(4, 9), (9, 1), (1, 7), (7, 8), (8, 4), (5, 6), (6, 2), (2, 3), (3, 0), (0, 5)] (by simp only [AllG]; exact ⟨e4_9, e9_1, e1_7, hx7, e8_4, e5_6, e6_2, e2_3, hx3, e0_5, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 2] [5, 1, 7, 3] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, hx3, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 1, 7, 8] [5, 6, 2, 3] [(4, 0), (0, 1), (1, 7), (7, 8), (8, 0), (5, 6), (6, 2), (2, 3), (3, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e8_0, e5_6, e6_2, e2_3, hx3, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 1, 7, 8] [5, 6, 2, 3] [(4, 0), (0, 1), (1, 7), (7, 8), (8, 0), (5, 6), (6, 2), (2, 3), (3, 5)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e8_0, e5_6, e6_2, e2_3, hx3, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 1, 7, 8] [5, 6, 2, 3] [(4, 0), (0, 1), (1, 7), (7, 8), (8, 0), (5, 6), (6, 2), (2, 3), (3, 6)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e8_0, e5_6, e6_2, e2_3, hx3, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 2] [5, 1, 7, 3] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 7)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, hx3, trivial⟩) (by decide +kernel)
              · exact key2 [4, 0, 2] [5, 1, 7, 3, 9] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 9), (9, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, hx3, e9_1, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 7, 9] [5, 6, 2, 3, 8] [(4, 0), (0, 1), (1, 7), (7, 9), (9, 0), (5, 6), (6, 2), (2, 3), (3, 8), (8, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, hx7, e9_0, e5_6, e6_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 2] [5, 1, 7, 3, 8] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 3)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 2] [5, 1, 7, 3, 8] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 2] [5, 1, 7, 3, 8, 6] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, e6_1, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 2] [5, 1, 7, 3, 8] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 7)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 2] [5, 1, 7, 3, 8, 9] [(4, 0), (0, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 9), (9, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, e9_1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 3] [5, 1, 2, 9] [(4, 0), (0, 3), (3, 4), (5, 1), (1, 2), (2, 9), (9, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e3_4, e5_1, e1_2, hx2, e9_1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0] [5, 1, 2, 9] [(4, 0), (0, 4), (5, 1), (1, 2), (2, 9), (9, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e5_1, e1_2, hx2, e9_1, trivial⟩) (by decide +kernel)
        · rcases (show x8 = 1 ∨ x8 = 2 ∨ x8 = 3 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key2 [4, 0, 6, 2] [5, 1, 7, 3, 8] [(4, 0), (0, 6), (6, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e6_2, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 6, 9] [5, 1, 2, 3, 8] [(4, 0), (0, 6), (6, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 8), (8, 2)] (by simp only [AllG]; exact ⟨e4_0, hx0, hx6, e9_0, e5_1, e1_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 6, 2] [5, 1, 7, 3, 8] [(4, 0), (0, 6), (6, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 3)] (by simp only [AllG]; exact ⟨e4_0, hx0, e6_2, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 6, 2] [5, 1, 7, 3, 8] [(4, 0), (0, 6), (6, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e6_2, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · rcases (show x9 = 2 ∨ x9 = 3 ∨ x9 = 4 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key2 [4, 0, 1, 7, 3] [5, 6, 2, 9] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, hx9, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 2] [5, 6, 9, 3, 8] [(4, 0), (0, 1), (1, 2), (2, 4), (5, 6), (6, 9), (9, 3), (3, 8), (8, 6)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_2, e2_4, e5_6, hx6, hx9, e3_8, hx8, trivial⟩) (by decide +kernel)
            · exact key2 [4, 9] [5, 1, 2, 3, 8, 0] [(4, 9), (9, 4), (5, 1), (1, 2), (2, 3), (3, 8), (8, 0), (0, 1)] (by simp only [AllG]; exact ⟨e4_9, hx9, e5_1, e1_2, e2_3, e3_8, e8_0, e0_1, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 2, 3] [5, 6, 9] [(4, 0), (0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 9), (9, 5)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_2, e2_3, e3_4, e5_6, hx6, hx9, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 2, 3] [5, 6, 9] [(4, 0), (0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 9), (9, 6)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_2, e2_3, e3_4, e5_6, hx6, hx9, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 2] [5, 6, 9, 7, 3, 8] [(4, 0), (0, 1), (1, 2), (2, 4), (5, 6), (6, 9), (9, 7), (7, 3), (3, 8), (8, 6)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_2, e2_4, e5_6, hx6, hx9, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 2, 3] [5, 6, 9, 8] [(4, 0), (0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 9), (9, 8), (8, 6)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_2, e2_3, e3_4, e5_6, hx6, hx9, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 6, 2] [5, 1, 7, 3, 8] [(4, 0), (0, 6), (6, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 7)] (by simp only [AllG]; exact ⟨e4_0, hx0, e6_2, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 6, 2] [5, 1, 7, 3, 8, 9] [(4, 0), (0, 6), (6, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 9), (9, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e6_2, e2_4, e5_1, e1_7, e7_3, e3_8, hx8, e9_1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 7, 3] [5, 1, 2, 9] [(4, 0), (0, 7), (7, 3), (3, 4), (5, 1), (1, 2), (2, 9), (9, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e7_3, e3_4, e5_1, e1_2, hx2, e9_1, trivial⟩) (by decide +kernel)
        · exact key2 [4, 0, 8] [5, 1, 2, 9] [(4, 0), (0, 8), (8, 0), (5, 1), (1, 2), (2, 9), (9, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e8_0, e5_1, e1_2, hx2, e9_1, trivial⟩) (by decide +kernel)
        · rcases (show x8 = 1 ∨ x8 = 2 ∨ x8 = 3 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact key2 [4, 0, 9] [5, 1, 2, 3, 8] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 8), (8, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 9] [5, 1, 2, 3, 8] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 8), (8, 2)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 9] [5, 1, 2, 3, 8] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 8), (8, 3)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 9] [5, 1, 2, 3, 8] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 8), (8, 5)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, e3_8, hx8, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 9] [5, 1, 2, 3, 8, 6] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 8), (8, 6), (6, 1)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, e3_8, hx8, e6_1, trivial⟩) (by decide +kernel)
          · exact key2 [4, 0, 9] [5, 1, 2, 3, 8, 7] [(4, 0), (0, 9), (9, 0), (5, 1), (1, 2), (2, 3), (3, 8), (8, 7), (7, 2)] (by simp only [AllG]; exact ⟨e4_0, hx0, e9_0, e5_1, e1_2, e2_3, e3_8, hx8, e7_2, trivial⟩) (by decide +kernel)
          · rcases (show x9 = 2 ∨ x9 = 3 ∨ x9 = 4 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact key2 [4, 0, 1, 7, 3] [5, 6, 2, 9] [(4, 0), (0, 1), (1, 7), (7, 3), (3, 4), (5, 6), (6, 2), (2, 9), (9, 2)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_7, e7_3, e3_4, e5_6, e6_2, hx2, hx9, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 2] [5, 6, 9, 3, 8] [(4, 0), (0, 1), (1, 2), (2, 4), (5, 6), (6, 9), (9, 3), (3, 8), (8, 9)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_2, e2_4, e5_6, hx6, hx9, e3_8, hx8, trivial⟩) (by decide +kernel)
            · exact key2 [4, 9] [5, 1, 2, 3, 8, 0] [(4, 9), (9, 4), (5, 1), (1, 2), (2, 3), (3, 8), (8, 0), (0, 1)] (by simp only [AllG]; exact ⟨e4_9, hx9, e5_1, e1_2, e2_3, e3_8, e8_0, e0_1, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 2, 3] [5, 6, 9] [(4, 0), (0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 9), (9, 5)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_2, e2_3, e3_4, e5_6, hx6, hx9, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 2, 3] [5, 6, 9] [(4, 0), (0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 9), (9, 6)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_2, e2_3, e3_4, e5_6, hx6, hx9, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 2] [5, 6, 9, 7, 3, 8] [(4, 0), (0, 1), (1, 2), (2, 4), (5, 6), (6, 9), (9, 7), (7, 3), (3, 8), (8, 9)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_2, e2_4, e5_6, hx6, hx9, e7_3, e3_8, hx8, trivial⟩) (by decide +kernel)
            · exact key2 [4, 0, 1, 2, 3] [5, 6, 9, 8] [(4, 0), (0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 9), (9, 8), (8, 9)] (by simp only [AllG]; exact ⟨e4_0, e0_1, e1_2, e2_3, e3_4, e5_6, hx6, hx9, hx8, trivial⟩) (by decide +kernel)
    · exact key2 [4, 6, 2] [5, 1, 7, 3, 8, 0] [(4, 6), (6, 2), (2, 4), (5, 1), (1, 7), (7, 3), (3, 8), (8, 0), (0, 1)] (by simp only [AllG]; exact ⟨hx4, e6_2, e2_4, e5_1, e1_7, e7_3, e3_8, e8_0, e0_1, trivial⟩) (by decide +kernel)
    · exact key2 [4, 7, 2, 3] [5, 6, 9, 0] [(4, 7), (7, 2), (2, 3), (3, 4), (5, 6), (6, 9), (9, 0), (0, 5)] (by simp only [AllG]; exact ⟨hx4, e7_2, e2_3, e3_4, e5_6, hx6, e9_0, e0_5, trivial⟩) (by decide +kernel)
    · exact key2 [4, 8] [5, 6, 9, 0] [(4, 8), (8, 4), (5, 6), (6, 9), (9, 0), (0, 5)] (by simp only [AllG]; exact ⟨hx4, e8_4, e5_6, hx6, e9_0, e0_5, trivial⟩) (by decide +kernel)
