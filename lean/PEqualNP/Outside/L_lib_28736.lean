import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Logic.Function.Iterate
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28736_aux

def Nd : List (List ℕ) := [[1, 5], [2, 7], [3, 4], [4, 9], [0, 10], [1, 6], [1, 2], [2, 8], [2, 3], [0, 4], [0, 1]]

def Concl (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

inductive AllArcs (M : List (List ℕ)) : List (ℕ × ℕ) → Prop
  | nil : AllArcs M []
  | cons {v w : ℕ} {P : List (ℕ × ℕ)} : w ∈ M.getD v [] → AllArcs M P → AllArcs M ((v, w) :: P)

theorem AllArcs.mem {M : List (List ℕ)} {P : List (ℕ × ℕ)} (h : AllArcs M P) :
    ∀ e ∈ P, e.2 ∈ M.getD e.1 [] := by
  induction h with
  | nil => intro e he; simp at he
  | cons hw _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hw
    · exact ih e he

theorem walk_of (M : List (List ℕ)) (S : List ℕ) (s : ℕ) (hs : s ∈ S)
    (h : ∀ v ∈ S, ∃ w ∈ S, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = s ∧ (∀ i, p (i + 1) ∈ M.getD (p i) []) ∧ ∀ i, p i ∈ S := by
  classical
  let f : ℕ → ℕ := fun v => if hv : v ∈ S then Classical.choose (h v hv) else v
  have hf : ∀ v ∈ S, f v ∈ S ∧ f v ∈ M.getD v [] := by
    intro v hv
    have := Classical.choose_spec (h v hv)
    simp only [f, dif_pos hv]
    exact this
  have hin : ∀ i, f^[i] s ∈ S := by
    intro i
    induction i with
    | zero => exact hs
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hf _ ih).1
  refine ⟨fun i => f^[i] s, rfl, ?_, hin⟩
  intro i
  show f^[i + 1] s ∈ M.getD (f^[i] s) []
  rw [Function.iterate_succ_apply']
  exact (hf _ (hin i)).2

theorem lf {M : List (List ℕ)} {P : List (ℕ × ℕ)} (hP : AllArcs M P) (S T : List ℕ)
    (hc : 0 ∈ S ∧ 3 ∈ T ∧ (∀ x ∈ S, x ∉ T) ∧ (∀ v ∈ S, ∃ w ∈ S, (v, w) ∈ P) ∧
      (∀ v ∈ T, ∃ w ∈ T, (v, w) ∈ P)) : Concl M := by
  obtain ⟨h0, h3, hd, hS, hT⟩ := hc
  have hA := hP.mem
  obtain ⟨p, hp0, hp, hpS⟩ := walk_of M S 0 h0 (by
    intro v hv
    obtain ⟨w, hw, he⟩ := hS v hv
    exact ⟨w, hw, hA _ he⟩)
  obtain ⟨q, hq0, hq, hqT⟩ := walk_of M T 3 h3 (by
    intro v hv
    obtain ⟨w, hw, he⟩ := hT v hv
    exact ⟨w, hw, hA _ he⟩)
  refine ⟨p, q, hp0, hq0, fun i => ⟨hp i, hq i⟩, ?_⟩
  intro i j hij
  exact hd _ (hpS i) (hij ▸ hqT j)

theorem extra (L : List ℕ) (a b : ℕ) (h : 3 ≤ L.toFinset.card) :
    ∃ x ∈ L, x ≠ a ∧ x ≠ b := by
  by_contra hc
  push_neg at hc
  have hsub : L.toFinset ⊆ {a, b} := by
    intro x hx
    rw [List.mem_toFinset] at hx
    by_cases hxa : x = a
    · simp [hxa]
    · simp [hc x hx hxa]
  have h1 := Finset.card_le_card hsub
  have h2 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub0 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(0, 2), (7, 3), (5, 2), (6, 3), (3, 0), (8, 9), (9, 2), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
  have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
  rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx1 hK
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 6, 7, 8, 9] [2, 3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 2, 6, 7, 8, 9, 10] [1, 3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 6, 7, 8, 9] [2, 3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 9] [1, 3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 6, 7, 8, 9, 10] [2, 3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 8, 9] [2, 3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 9] [3, 4, 8, 10] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 6, 7, 8, 9, 10] [2, 3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub1 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(0, 3), (7, 3), (5, 2), (6, 3), (3, 0), (8, 9), (9, 2), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
  have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
  rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx1 hK
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 6, 7, 8, 9] [2, 3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 6, 7, 8, 9, 10] [2, 3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 6, 7, 8, 9] [2, 3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 9] [1, 3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 6, 7, 8, 9, 10] [2, 3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 8, 9] [2, 3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 9] [3, 4, 8, 10] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 6, 7, 8, 9, 10] [2, 3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub2 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(0, 6), (7, 3), (5, 2), (6, 3), (3, 0), (8, 9), (9, 2), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
  have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
  rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx1 hK
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 6, 7, 8, 9] [2, 3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 2, 6, 7, 8, 9, 10] [1, 3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 6, 7, 8, 9] [2, 3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 9] [1, 3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 6, 7, 8, 9, 10] [2, 3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 8, 9] [2, 3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 9] [3, 4, 8, 10] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 6, 7, 8, 9, 10] [2, 3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub3 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(7, 9), (5, 2), (6, 3), (3, 0), (8, 9), (9, 2), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
  have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
  rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx10 hK
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 6, 7, 8, 9] [2, 3, 4, 5, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
  ·
    obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
    have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
    rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx1 hK
    ·
      exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 9] [3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 6, 7, 8, 9, 10] [2, 3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 9, 10] [1, 3, 4, 7, 8] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 6, 7, 8, 9, 10] [2, 3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub4 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(0, 2), (7, 3), (5, 3), (6, 3), (3, 0), (8, 9), (9, 2), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
  have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
  rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx1 hK
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 9] [1, 3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 9] [3, 4, 8, 10] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub5 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(0, 3), (7, 3), (5, 3), (6, 3), (3, 0), (8, 9), (9, 2), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
  have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
  rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx1 hK
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 9] [1, 3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 9] [3, 4, 8, 10] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub6 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(0, 6), (7, 3), (5, 3), (6, 3), (3, 0), (8, 9), (9, 2), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
  have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
  rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx1 hK
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 9] [1, 3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 9] [3, 4, 8, 10] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub7 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(7, 9), (5, 3), (6, 3), (3, 0), (8, 9), (9, 2), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
  have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
  rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx10 hK
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
  ·
    obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
    have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
    rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx1 hK
    ·
      exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 9] [3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 6, 10] [2, 3, 9] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 9, 10] [1, 3, 4, 7, 8] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub8 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(8, 5), (5, 2), (3, 0), (0, 3), (6, 4), (9, 5), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 2 8 (hM 7 (by norm_num)).2.2
  have hr7 := (hM 7 (by norm_num)).2.1 x7 hx7
  rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 9 ∨ x7 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx7 hK
  ·
    exact lf hK [0, 1, 4, 6, 7, 10] [2, 3, 5, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 6, 7, 10] [2, 3, 5, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
        have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
        rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx10 hK
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 9] [1, 3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8] [1, 3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 6, 7, 10] [2, 3, 5, 9] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 9, 10] [1, 3, 4, 7, 8] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 8, 9, 10] [3, 4, 5, 6, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
        have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
        rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx2 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 8, 9] [3, 4, 5, 6, 7, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
          have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
          rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx4 hK
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 8, 9, 10] [3, 4, 5, 6, 7] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
  ·
    exact lf hK [0, 1, 4, 6, 7, 10] [2, 3, 5, 9] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 9] [2, 3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
        have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
        rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx2 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 9] [3, 4, 7, 8, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
          have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
          rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx4 hK
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
          ·
            exact lf hK [0, 1, 6, 7, 9, 10] [2, 3, 4, 5] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
  ·
    exact lf hK [0, 1, 4, 6, 7, 10] [2, 3, 5, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub9 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(8, 9), (5, 2), (3, 0), (0, 3), (6, 4), (9, 5), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 2 8 (hM 7 (by norm_num)).2.2
  have hr7 := (hM 7 (by norm_num)).2.1 x7 hx7
  rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 9 ∨ x7 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx7 hK
  ·
    exact lf hK [0, 1, 4, 6, 7, 10] [2, 3, 5, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 6, 7, 10] [2, 3, 5, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 6, 7, 8, 9] [2, 3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
        have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
        rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx10 hK
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 6, 7, 8, 9] [2, 3, 4, 5, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 9] [1, 3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8] [1, 3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 6, 7, 8, 9, 10] [2, 3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 6, 7, 10] [2, 3, 5, 9] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 8, 9] [2, 3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
        have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
        rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx2 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 8, 9] [3, 4, 5, 6, 7, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
          have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
          rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx4 hK
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
          ·
            exact lf hK [0, 1, 6, 7, 8, 9, 10] [2, 3, 4, 5] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 8, 9, 10] [3, 4, 5, 6, 7] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7] [3, 4, 9, 10] (by decide)
  ·
    exact lf hK [0, 1, 4, 6, 7, 10] [2, 3, 5, 9] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 8, 9] [2, 3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
        have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
        rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx2 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 9] [3, 4, 7, 8, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
          have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
          rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx4 hK
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
          ·
            exact lf hK [0, 1, 6, 7, 8, 9, 10] [2, 3, 4, 5] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 10] [2, 3, 5, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 9, 10] [1, 3, 4, 7, 8] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 6, 7, 8, 9, 10] [2, 3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 6, 7, 10] [2, 3, 5, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub10 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(8, 5), (5, 4), (3, 0), (0, 3), (6, 4), (9, 5), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
  have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
  rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx10 hK
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 9, 10] [1, 3, 4, 7, 8] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
  ·
    obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
    have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
    rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx1 hK
    ·
      exact lf hK [0, 1, 4, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 9] [3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 4, 10] [2, 3, 5, 6, 9] (by decide)
  ·
    obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 2 8 (hM 7 (by norm_num)).2.2
    have hr7 := (hM 7 (by norm_num)).2.1 x7 hx7
    rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 9 ∨ x7 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx7 hK
    ·
      exact lf hK [0, 1, 4, 7, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 7, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 7, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 4, 7, 10] [2, 3, 5, 6, 9] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub11 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(8, 6), (5, 4), (3, 0), (0, 3), (6, 4), (9, 5), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
  have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
  rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx10 hK
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 9, 10] [1, 3, 4, 7, 8] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
    have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
    rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx1 hK
    ·
      exact lf hK [0, 1, 4, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 9] [3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 4, 10] [2, 3, 5, 6, 9] (by decide)
  ·
    obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 2 8 (hM 7 (by norm_num)).2.2
    have hr7 := (hM 7 (by norm_num)).2.1 x7 hx7
    rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 9 ∨ x7 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx7 hK
    ·
      exact lf hK [0, 1, 4, 7, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 7, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 7, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 4, 7, 10] [2, 3, 5, 6, 9] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub12 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(8, 9), (5, 4), (3, 0), (0, 3), (6, 4), (9, 5), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
  have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
  rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx10 hK
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
  ·
    obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
    have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
    rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx1 hK
    ·
      exact lf hK [0, 1, 4, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 9] [3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 4, 10] [2, 3, 5, 6, 9] (by decide)
  ·
    obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 2 8 (hM 7 (by norm_num)).2.2
    have hr7 := (hM 7 (by norm_num)).2.1 x7 hx7
    rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 9 ∨ x7 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx7 hK
    ·
      exact lf hK [0, 1, 4, 7, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 7, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 7, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 4, 7, 10] [2, 3, 5, 6, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 9, 10] [1, 3, 4, 7, 8] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub13 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(5, 10), (3, 0), (0, 3), (6, 4), (9, 5), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
  have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
  rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx4 hK
  ·
    exact lf hK [0, 5, 9, 10] [1, 2, 3, 4] (by decide)
  ·
    exact lf hK [0, 5, 9, 10] [2, 3, 4] (by decide)
  ·
    exact lf hK [0, 5, 9, 10] [3, 4] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
    ·
      exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
    ·
      exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
    ·
      exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
    ·
      exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
  ·
    exact lf hK [0, 5, 9, 10] [3, 4, 6] (by decide)
  ·
    exact lf hK [0, 5, 9, 10] [2, 3, 4, 7] (by decide)
  ·
    exact lf hK [0, 5, 9, 10] [3, 4, 8] (by decide)
  ·
    exact lf hK [0, 5, 10] [3, 4, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub14 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(5, 2), (8, 5), (3, 5), (0, 3), (6, 4), (9, 5), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 2 8 (hM 7 (by norm_num)).2.2
  have hr7 := (hM 7 (by norm_num)).2.1 x7 hx7
  rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 9 ∨ x7 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx7 hK
  ·
    exact lf hK [0, 1, 4, 6, 7, 9, 10] [2, 3, 5] (by decide)
  ·
    exact lf hK [0, 1, 4, 6, 7, 9, 10] [2, 3, 5] (by decide)
  ·
    obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
    have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
    rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx1 hK
    ·
      exact lf hK [0, 1, 4, 6, 9, 10] [2, 3, 5] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
        have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
        rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx10 hK
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 6, 9, 10] [2, 3, 5] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
        have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
        rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx2 hK
        ·
          exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
        ·
          obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
          have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
          rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx4 hK
          ·
            exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
      ·
        exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 1, 4, 6, 9, 10] [2, 3, 5] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
        have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
        rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx10 hK
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 9] [1, 3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 6, 9, 10] [2, 3, 5] (by decide)
    ·
      exact lf hK [0, 1, 4, 6, 9, 10] [2, 3, 5] (by decide)
  ·
    exact lf hK [0, 1, 4, 6, 7, 9, 10] [2, 3, 5] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 7, 8, 9] [3, 4, 5, 6, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 9, 10] [1, 3, 4, 7, 8] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 8, 9, 10] [3, 4, 5, 6, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 6, 9, 10] [2, 3, 5] (by decide)
      ·
        obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
        have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
        rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx2 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 8, 9] [3, 4, 5, 6, 7, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
          have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
          rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx4 hK
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 8, 9, 10] [3, 4, 5, 6, 7] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 9, 10] [2, 3, 5] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 9, 10] [2, 3, 5] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 9, 10] [2, 3, 5] (by decide)
      ·
        exact lf hK [0, 1, 4, 6, 9, 10] [2, 3, 5] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
  ·
    exact lf hK [0, 1, 4, 6, 7, 9, 10] [2, 3, 5] (by decide)
  ·
    exact lf hK [0, 1, 4, 6, 7, 9, 10] [2, 3, 5] (by decide)
  ·
    exact lf hK [0, 1, 4, 6, 7, 9, 10] [2, 3, 5] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub15 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(5, 4), (8, 5), (3, 5), (0, 3), (6, 4), (9, 5), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 2 8 (hM 7 (by norm_num)).2.2
  have hr7 := (hM 7 (by norm_num)).2.1 x7 hx7
  rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 9 ∨ x7 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx7 hK
  ·
    exact lf hK [0, 1, 4, 7, 9, 10] [2, 3, 5, 6] (by decide)
  ·
    exact lf hK [0, 1, 4, 7, 9, 10] [2, 3, 5, 6] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
        have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
        rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx1 hK
        ·
          exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
        ·
          exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 7, 9, 10] [2, 3, 5, 6] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 9, 10] [1, 3, 4, 7, 8] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 8, 9, 10] [3, 4, 5, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
      ·
        obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
        have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
        rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx2 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 8, 9] [3, 4, 5, 7, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
          have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
          rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx4 hK
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 6, 8, 9, 10] [3, 4, 5, 7] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
      ·
        exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 9] [3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
      ·
        obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
        have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
        rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx2 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 8, 9] [3, 4, 6, 7, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
          have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
          rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx4 hK
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 8, 9, 10] [3, 4, 6, 7] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
      ·
        exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
  ·
    exact lf hK [0, 1, 4, 7, 9, 10] [2, 3, 5, 6] (by decide)
  ·
    exact lf hK [0, 1, 4, 7, 9, 10] [2, 3, 5, 6] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub16 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(5, 10), (8, 5), (3, 5), (0, 3), (6, 4), (9, 5), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
  have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
  rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx10 hK
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 2, 4, 6, 7, 8, 9] [3, 5, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
  ·
    exact lf hK [0, 1, 2, 4, 6, 9] [3, 5, 7, 8, 10] (by decide)
  ·
    exact lf hK [0, 1, 2, 4, 6, 7, 9] [3, 5, 8, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub17 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(8, 6), (3, 5), (0, 3), (6, 4), (9, 5), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x5, hx5, hxa5, hxb5⟩ := extra _ 1 6 (hM 5 (by norm_num)).2.2
  have hr5 := (hM 5 (by norm_num)).2.1 x5 hx5
  rcases (show x5 = 0 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 ∨ x5 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx5 hK
  ·
    exact lf hK [0, 5, 9] [1, 2, 3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 4, 6, 7, 8, 9, 10] [2, 3, 5] (by decide)
  ·
    exact lf hK [0, 1, 2, 4, 6, 7, 8, 9, 10] [3, 5] (by decide)
  ·
    obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 2 8 (hM 7 (by norm_num)).2.2
    have hr7 := (hM 7 (by norm_num)).2.1 x7 hx7
    rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 9 ∨ x7 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx7 hK
    ·
      exact lf hK [0, 1, 4, 7, 9, 10] [2, 3, 5, 6] (by decide)
    ·
      exact lf hK [0, 1, 4, 7, 9, 10] [2, 3, 5, 6] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
        have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
        rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx10 hK
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
        have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
        rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx10 hK
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
        ·
          obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
          have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
          rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx1 hK
          ·
            exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
          ·
            exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
          ·
            exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 7, 9, 10] [2, 3, 5, 6] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 7, 9] [3, 4, 6, 10] (by decide)
      ·
        obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
        have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
        rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx1 hK
        ·
          exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
        ·
          obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
          have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
          rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx2 hK
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 1, 2, 6, 8, 9] [3, 4, 5, 7, 10] (by decide)
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
          ·
            obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
            have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
            rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals have hK := AllArcs.cons hx4 hK
            ·
              exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
            ·
              exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
            ·
              exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
            ·
              exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
            ·
              exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
            ·
              exact lf hK [0, 1, 2, 6, 8, 9, 10] [3, 4, 5, 7] (by decide)
            ·
              exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
            ·
              exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
        ·
          exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
        ·
          exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
        have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
        rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx2 hK
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
        ·
          obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
          have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
          rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx4 hK
          ·
            exact lf hK [0, 2, 5, 6, 9, 10] [1, 3, 4, 7, 8] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 8, 9, 10] [3, 4, 6, 7] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
      ·
        obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
        have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
        rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx1 hK
        ·
          exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
        ·
          obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
          have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
          rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx2 hK
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 8, 9] [3, 4, 6, 7, 10] (by decide)
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
          ·
            obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
            have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
            rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals have hK := AllArcs.cons hx4 hK
            ·
              exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
            ·
              exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
            ·
              exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
            ·
              exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
            ·
              exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
            ·
              exact lf hK [0, 1, 2, 5, 8, 9, 10] [3, 4, 6, 7] (by decide)
            ·
              exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
            ·
              exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
        ·
          exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
        ·
          exact lf hK [0, 1, 4, 9, 10] [2, 3, 5, 6] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 1, 4, 7, 9, 10] [2, 3, 5, 6] (by decide)
    ·
      exact lf hK [0, 1, 4, 7, 9, 10] [2, 3, 5, 6] (by decide)
  ·
    exact lf hK [0, 1, 2, 4, 6, 9, 10] [3, 5, 7, 8] (by decide)
  ·
    exact lf hK [0, 1, 2, 4, 6, 7, 9, 10] [3, 5, 8] (by decide)
  ·
    exact lf hK [0, 1, 2, 4, 6, 7, 8, 10] [3, 5, 9] (by decide)
  ·
    obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
    have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
    rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx4 hK
    ·
      exact lf hK [0, 5, 9, 10] [1, 2, 3, 4] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 7, 8, 9, 10] [3, 4, 5, 6] (by decide)
    ·
      exact lf hK [0, 5, 9, 10] [3, 4, 6] (by decide)
    ·
      exact lf hK [0, 5, 9, 10] [2, 3, 4, 7] (by decide)
    ·
      exact lf hK [0, 5, 9, 10] [3, 4, 8] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub18 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(3, 6), (0, 3), (6, 4), (9, 5), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x5, hx5, hxa5, hxb5⟩ := extra _ 1 6 (hM 5 (by norm_num)).2.2
  have hr5 := (hM 5 (by norm_num)).2.1 x5 hx5
  rcases (show x5 = 0 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 ∨ x5 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx5 hK
  ·
    exact lf hK [0, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 2, 4, 5, 9, 10] [1, 3, 6, 7, 8] (by decide)
  ·
    exact lf hK [0, 1, 2, 4, 6, 7, 8, 10] [3, 5, 9] (by decide)
  ·
    exact lf hK [0, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 1, 2, 4, 6, 10] [3, 5, 7, 8, 9] (by decide)
  ·
    exact lf hK [0, 1, 2, 4, 6, 7, 10] [3, 5, 8, 9] (by decide)
  ·
    exact lf hK [0, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 4, 5, 9, 10] [2, 3, 6] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub19 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(0, 7), (6, 4), (9, 5), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
  have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
  rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx1 hK
  ·
    exact lf hK [0, 1, 4, 10] [2, 3, 5, 6, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 6, 7, 8, 10] [1, 3, 5, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 10] [2, 3, 5, 6, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 6, 7, 8, 10] [1, 3, 5, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 7, 8, 10] [1, 3, 5, 6, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 6, 7, 10] [1, 3, 5, 8, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 6, 7, 8, 10] [1, 3, 5, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 10] [2, 3, 5, 6, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub20 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(0, 8), (6, 4), (9, 5), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 2 8 (hM 7 (by norm_num)).2.2
  have hr7 := (hM 7 (by norm_num)).2.1 x7 hx7
  rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 9 ∨ x7 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx7 hK
  ·
    exact lf hK [0, 1, 4, 7, 10] [2, 3, 5, 6, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 7, 10] [2, 3, 5, 6, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 6, 8, 10] [1, 3, 5, 7, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 7, 10] [2, 3, 5, 6, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 6, 8, 10] [1, 3, 5, 7, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 8, 10] [1, 3, 5, 6, 7, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 6, 8, 10] [1, 3, 5, 7, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 7, 10] [2, 3, 5, 6, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub21 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(6, 10), (9, 5), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
  have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
  rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx4 hK
  ·
    exact lf hK [0, 5, 6, 9, 10] [1, 2, 3, 4] (by decide)
  ·
    exact lf hK [0, 5, 6, 9, 10] [2, 3, 4] (by decide)
  ·
    exact lf hK [0, 5, 6, 9, 10] [3, 4] (by decide)
  ·
    obtain ⟨x8, hx8, hxa8, hxb8⟩ := extra _ 2 3 (hM 8 (by norm_num)).2.2
    have hr8 := (hM 8 (by norm_num)).2.1 x8 hx8
    rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx8 hK
    ·
      exact lf hK [0, 1, 7, 8, 9, 10] [2, 3, 4, 5, 6] (by decide)
    ·
      exact lf hK [0, 1, 7, 8, 9, 10] [2, 3, 4, 5, 6] (by decide)
    ·
      exact lf hK [0, 1, 4, 7, 8, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 7, 8] [3, 5, 6, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 7] [3, 5, 6, 8, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 7, 8] [3, 5, 6, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 7, 8] [3, 5, 6, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 7] [3, 5, 6, 8, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 1, 7, 8, 9, 10] [2, 3, 4, 5, 6] (by decide)
    ·
      exact lf hK [0, 1, 7, 8, 9, 10] [2, 3, 4, 5, 6] (by decide)
    ·
      exact lf hK [0, 1, 7, 8, 9, 10] [2, 3, 4, 5, 6] (by decide)
  ·
    obtain ⟨x8, hx8, hxa8, hxb8⟩ := extra _ 2 3 (hM 8 (by norm_num)).2.2
    have hr8 := (hM 8 (by norm_num)).2.1 x8 hx8
    rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx8 hK
    ·
      exact lf hK [0, 1, 5, 7, 8, 9, 10] [2, 3, 4, 6] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9, 10] [2, 3, 4, 6] (by decide)
    ·
      exact lf hK [0, 1, 4, 7, 8, 10] [2, 3, 5, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9, 10] [2, 3, 4, 6] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 7, 8] [3, 5, 6, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 7, 8] [3, 5, 6, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4] [3, 5, 6, 7, 8, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 7] [3, 5, 6, 8, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9, 10] [2, 3, 4, 6] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9, 10] [2, 3, 4, 6] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9, 10] [2, 3, 4, 6] (by decide)
  ·
    exact lf hK [0, 5, 6, 9, 10] [2, 3, 4, 7] (by decide)
  ·
    exact lf hK [0, 5, 6, 9, 10] [3, 4, 8] (by decide)
  ·
    exact lf hK [0, 5, 6, 10] [3, 4, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub22 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(7, 3), (5, 3), (3, 0), (8, 6), (6, 4), (9, 6), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x0, hx0, hxa0, hxb0⟩ := extra _ 1 5 (hM 0 (by norm_num)).2.2
  have hr0 := (hM 0 (by norm_num)).2.1 x0 hx0
  rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 6 ∨ x0 = 7 ∨ x0 = 8 ∨ x0 = 9 ∨ x0 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx0 hK
  ·
    exact lf hK [0, 2, 4, 8, 10] [1, 3, 6, 7, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
        have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
        rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx10 hK
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 9] [1, 3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8] [1, 3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 4, 10] [2, 3, 6, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
        have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
        rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx10 hK
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 9] [1, 3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8] [1, 3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
    have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
    rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx1 hK
    ·
      exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 2, 4, 7, 8, 10] [1, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 2, 4, 7, 8, 10] [1, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 2, 4, 7, 10] [1, 3, 6, 8, 9] (by decide)
    ·
      exact lf hK [0, 2, 4, 7, 8, 10] [1, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 8, 10] [1, 3, 6, 7, 9] (by decide)
  ·
    exact lf hK [0, 9] [1, 2, 3, 4, 10] (by decide)
  ·
    exact lf hK [0, 4, 10] [2, 3, 6, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub23 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(7, 6), (5, 3), (3, 0), (8, 6), (6, 4), (9, 6), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
  have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
  rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx10 hK
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 9, 10] [1, 3, 4, 7, 8] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 8, 9, 10] [3, 4, 6, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
    have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
    rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx1 hK
    ·
      exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 8, 9] [3, 4, 6, 7, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 8, 9, 10] [3, 4, 6, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub24 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(7, 9), (5, 3), (3, 0), (8, 6), (6, 4), (9, 6), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
  have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
  rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx10 hK
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
  ·
    exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 7, 9] [3, 4, 6, 10] (by decide)
  ·
    obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
    have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
    rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx1 hK
    ·
      exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 9] [3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
  ·
    exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub25 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(5, 7), (3, 0), (8, 6), (6, 4), (9, 6), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
  have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
  rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx1 hK
  ·
    exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 5, 7, 8, 10] [1, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 5, 7, 8, 10] [1, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 5, 7, 10] [1, 3, 6, 8, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 5, 7, 8, 10] [1, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub26 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(5, 8), (3, 0), (8, 6), (6, 4), (9, 6), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 2 8 (hM 7 (by norm_num)).2.2
  have hr7 := (hM 7 (by norm_num)).2.1 x7 hx7
  rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 9 ∨ x7 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx7 hK
  ·
    exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 5, 8, 10] [1, 3, 6, 7, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 5, 8, 10] [1, 3, 6, 7, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 5, 8, 10] [1, 3, 6, 7, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub27 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(3, 5), (8, 6), (6, 4), (9, 6), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x5, hx5, hxa5, hxb5⟩ := extra _ 1 6 (hM 5 (by norm_num)).2.2
  have hr5 := (hM 5 (by norm_num)).2.1 x5 hx5
  rcases (show x5 = 0 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 ∨ x5 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx5 hK
  ·
    exact lf hK [0, 4, 5, 10] [2, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 6, 7, 8, 9, 10] [2, 3, 5] (by decide)
  ·
    exact lf hK [0, 1, 2, 4, 6, 7, 8, 9, 10] [3, 5] (by decide)
  ·
    exact lf hK [0, 4, 5, 10] [2, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 1, 2, 4, 6, 9, 10] [3, 5, 7, 8] (by decide)
  ·
    exact lf hK [0, 1, 2, 4, 6, 7, 9, 10] [3, 5, 8] (by decide)
  ·
    exact lf hK [0, 5, 9] [1, 2, 3, 4, 10] (by decide)
  ·
    exact lf hK [0, 4, 5, 10] [2, 3, 6, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub28 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(0, 3), (5, 3), (7, 3), (3, 6), (8, 6), (6, 4), (9, 6), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
  have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
  rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx1 hK
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 9] [1, 3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub29 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(0, 6), (5, 3), (7, 3), (3, 6), (8, 6), (6, 4), (9, 6), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
  have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
  rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx1 hK
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 7, 9] [1, 3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub30 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(0, 7), (5, 3), (7, 3), (3, 6), (8, 6), (6, 4), (9, 6), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
  have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
  rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx1 hK
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 2, 4, 7, 8, 9, 10] [1, 3, 6] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 2, 4, 7, 8, 9, 10] [1, 3, 6] (by decide)
  ·
    exact lf hK [0, 2, 4, 7, 9, 10] [1, 3, 6, 8] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub31 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(5, 7), (7, 3), (3, 6), (8, 6), (6, 4), (9, 6), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
  have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
  rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx1 hK
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 2, 4, 5, 7, 8, 9, 10] [1, 3, 6] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 2, 4, 5, 7, 8, 9, 10] [1, 3, 6] (by decide)
  ·
    exact lf hK [0, 2, 4, 5, 7, 9, 10] [1, 3, 6, 8] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub32 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(7, 6), (3, 6), (8, 6), (6, 4), (9, 6), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x5, hx5, hxa5, hxb5⟩ := extra _ 1 6 (hM 5 (by norm_num)).2.2
  have hr5 := (hM 5 (by norm_num)).2.1 x5 hx5
  rcases (show x5 = 0 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 ∨ x5 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx5 hK
  ·
    exact lf hK [0, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 2, 4, 5, 8, 9, 10] [1, 3, 6, 7] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 9, 10] [1, 3, 4, 7, 8] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 8, 9, 10] [3, 4, 6, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
      ·
        obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
        have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
        rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx2 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 8, 9] [3, 4, 6, 7, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
          have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
          rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx4 hK
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 8, 9, 10] [3, 4, 6, 7] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
  ·
    exact lf hK [0, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
    have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
    rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx1 hK
    ·
      exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
    ·
      exact lf hK [0, 2, 4, 5, 7, 8, 9, 10] [1, 3, 6] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
    ·
      exact lf hK [0, 2, 4, 5, 7, 8, 9, 10] [1, 3, 6] (by decide)
    ·
      exact lf hK [0, 2, 4, 5, 7, 9, 10] [1, 3, 6, 8] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 2, 4, 5, 8, 9, 10] [1, 3, 6, 7] (by decide)
  ·
    exact lf hK [0, 4, 5, 9, 10] [2, 3, 6] (by decide)
  ·
    exact lf hK [0, 4, 5, 9, 10] [2, 3, 6] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub33 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(0, 3), (5, 3), (3, 0), (8, 9), (6, 4), (9, 6), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 2 8 (hM 7 (by norm_num)).2.2
  have hr7 := (hM 7 (by norm_num)).2.1 x7 hx7
  rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 9 ∨ x7 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx7 hK
  ·
    exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
        have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
        rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx10 hK
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 9] [1, 3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8] [1, 3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
        have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
        rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx2 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 8, 9] [3, 4, 6, 7, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
          have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
          rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx4 hK
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 8, 9, 10] [3, 4, 6, 7] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7] [3, 4, 9, 10] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
        have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
        rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx2 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 9] [3, 4, 7, 8, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
          have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
          rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx4 hK
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 9, 10] [1, 3, 4, 7, 8] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub34 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(0, 6), (5, 3), (3, 0), (8, 9), (6, 4), (9, 6), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 2 8 (hM 7 (by norm_num)).2.2
  have hr7 := (hM 7 (by norm_num)).2.1 x7 hx7
  rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 9 ∨ x7 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx7 hK
  ·
    exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
  ·
    obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
    have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
    rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx2 hK
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
        have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
        rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx10 hK
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 8, 9] [3, 4, 7, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 9] [1, 3, 4, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 7, 8] [1, 3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      exact lf hK [0, 2, 5, 6, 8, 9] [1, 3, 4, 7, 10] (by decide)
    ·
      obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
      have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
      rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx4 hK
      ·
        exact lf hK [0, 2, 5, 6, 8, 9, 10] [1, 3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
      ·
        exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 8, 9, 10] [3, 4, 7] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
        have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
        rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx2 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 8, 9] [3, 4, 6, 7, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
          have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
          rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx4 hK
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 8, 9, 10] [3, 4, 6, 7] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7] [3, 4, 9, 10] (by decide)
  ·
    obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
    have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
    rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx10 hK
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 6, 7, 8, 9] [3, 4, 5, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9] [3, 4, 6, 10] (by decide)
    ·
      obtain ⟨x1, hx1, hxa1, hxb1⟩ := extra _ 2 7 (hM 1 (by norm_num)).2.2
      have hr1 := (hM 1 (by norm_num)).2.1 x1 hx1
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 8 ∨ x1 = 9 ∨ x1 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx1 hK
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
        have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
        rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx2 hK
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 9] [3, 4, 7, 8, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 2, 5, 6, 7, 8, 9] [1, 3, 4, 10] (by decide)
        ·
          obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
          have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
          rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx4 hK
          ·
            exact lf hK [0, 2, 5, 6, 7, 8, 9, 10] [1, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
          ·
            exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
          ·
            exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 8, 9] [2, 3, 4, 7, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 6, 7, 9] [3, 4, 8, 10] (by decide)
    ·
      obtain ⟨x2, hx2, hxa2, hxb2⟩ := extra _ 3 4 (hM 2 (by norm_num)).2.2
      have hr2 := (hM 2 (by norm_num)).2.1 x2 hx2
      rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 ∨ x2 = 9 ∨ x2 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx2 hK
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
      ·
        exact lf hK [0, 2, 5, 6, 9] [1, 3, 4, 7, 8, 10] (by decide)
      ·
        obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
        have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
        rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx4 hK
        ·
          exact lf hK [0, 2, 5, 6, 9, 10] [1, 3, 4, 7, 8] (by decide)
        ·
          exact lf hK [0, 1, 5, 6, 7, 8, 9, 10] [2, 3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 9, 10] [3, 4] (by decide)
        ·
          exact lf hK [0, 1, 2, 6, 7, 8, 9, 10] [3, 4, 5] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 7, 8, 9, 10] [3, 4, 6] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 9, 10] [3, 4, 7, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 9, 10] [3, 4, 8] (by decide)
        ·
          exact lf hK [0, 1, 2, 5, 6, 7, 8, 10] [3, 4, 9] (by decide)
  ·
    exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem sub35 (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (hK : AllArcs M [(6, 10), (9, 6), (10, 1), (10, 0), (9, 4), (9, 0), (8, 3), (8, 2), (7, 8), (7, 2), (6, 2), (6, 1), (5, 6), (5, 1), (4, 10), (4, 0), (3, 9), (3, 4), (2, 4), (2, 3), (1, 7), (1, 2), (0, 5), (0, 1)]) : Concl M := by
  obtain ⟨x4, hx4, hxa4, hxb4⟩ := extra _ 0 10 (hM 4 (by norm_num)).2.2
  have hr4 := (hM 4 (by norm_num)).2.1 x4 hx4
  rcases (show x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 6 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx4 hK
  ·
    exact lf hK [0, 5, 6, 9, 10] [1, 2, 3, 4] (by decide)
  ·
    exact lf hK [0, 5, 6, 9, 10] [2, 3, 4] (by decide)
  ·
    exact lf hK [0, 5, 6, 9, 10] [3, 4] (by decide)
  ·
    obtain ⟨x8, hx8, hxa8, hxb8⟩ := extra _ 2 3 (hM 8 (by norm_num)).2.2
    have hr8 := (hM 8 (by norm_num)).2.1 x8 hx8
    rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx8 hK
    ·
      exact lf hK [0, 1, 7, 8, 9, 10] [2, 3, 4, 5, 6] (by decide)
    ·
      exact lf hK [0, 1, 7, 8, 9, 10] [2, 3, 4, 5, 6] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 7, 8, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 7, 8, 10] [2, 3, 6, 9] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 7, 8] [3, 5, 6, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 5, 7, 8] [3, 6, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 5] [3, 6, 7, 8, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 5, 7] [3, 6, 8, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 1, 7, 8, 9, 10] [2, 3, 4, 5, 6] (by decide)
    ·
      exact lf hK [0, 1, 7, 8, 9, 10] [2, 3, 4, 5, 6] (by decide)
    ·
      exact lf hK [0, 1, 7, 8, 9, 10] [2, 3, 4, 5, 6] (by decide)
  ·
    obtain ⟨x8, hx8, hxa8, hxb8⟩ := extra _ 2 3 (hM 8 (by norm_num)).2.2
    have hr8 := (hM 8 (by norm_num)).2.1 x8 hx8
    rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx8 hK
    ·
      exact lf hK [0, 1, 5, 7, 8, 9, 10] [2, 3, 4, 6] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9, 10] [2, 3, 4, 6] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 7, 8, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9, 10] [2, 3, 4, 6] (by decide)
    ·
      obtain ⟨x10, hx10, hxa10, hxb10⟩ := extra _ 0 1 (hM 10 (by norm_num)).2.2
      have hr10 := (hM 10 (by norm_num)).2.1 x10 hx10
      rcases (show x10 = 2 ∨ x10 = 3 ∨ x10 = 4 ∨ x10 = 5 ∨ x10 = 6 ∨ x10 = 7 ∨ x10 = 8 ∨ x10 = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx10 hK
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8, 9] [3, 4, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 7, 8] [3, 5, 6, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 5, 7, 8] [3, 6, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 5] [3, 6, 7, 8, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 5, 7] [3, 6, 8, 9, 10] (by decide)
      ·
        exact lf hK [0, 1, 5, 6, 7, 8] [3, 4, 9, 10] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9, 10] [2, 3, 4, 6] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9, 10] [2, 3, 4, 6] (by decide)
    ·
      exact lf hK [0, 1, 5, 7, 8, 9, 10] [2, 3, 4, 6] (by decide)
  ·
    exact lf hK [0, 5, 6, 9, 10] [2, 3, 4, 7] (by decide)
  ·
    exact lf hK [0, 5, 6, 9, 10] [3, 4, 8] (by decide)
  ·
    exact lf hK [0, 5, 6, 10] [3, 4, 9] (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem main (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 11 → (∀ w ∈ Nd.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) : Concl M := by
  have hK : AllArcs M [] := AllArcs.nil
  have hK := AllArcs.cons ((hM 0 (by norm_num)).1 1 (by decide)) hK
  have hK := AllArcs.cons ((hM 0 (by norm_num)).1 5 (by decide)) hK
  have hK := AllArcs.cons ((hM 1 (by norm_num)).1 2 (by decide)) hK
  have hK := AllArcs.cons ((hM 1 (by norm_num)).1 7 (by decide)) hK
  have hK := AllArcs.cons ((hM 2 (by norm_num)).1 3 (by decide)) hK
  have hK := AllArcs.cons ((hM 2 (by norm_num)).1 4 (by decide)) hK
  have hK := AllArcs.cons ((hM 3 (by norm_num)).1 4 (by decide)) hK
  have hK := AllArcs.cons ((hM 3 (by norm_num)).1 9 (by decide)) hK
  have hK := AllArcs.cons ((hM 4 (by norm_num)).1 0 (by decide)) hK
  have hK := AllArcs.cons ((hM 4 (by norm_num)).1 10 (by decide)) hK
  have hK := AllArcs.cons ((hM 5 (by norm_num)).1 1 (by decide)) hK
  have hK := AllArcs.cons ((hM 5 (by norm_num)).1 6 (by decide)) hK
  have hK := AllArcs.cons ((hM 6 (by norm_num)).1 1 (by decide)) hK
  have hK := AllArcs.cons ((hM 6 (by norm_num)).1 2 (by decide)) hK
  have hK := AllArcs.cons ((hM 7 (by norm_num)).1 2 (by decide)) hK
  have hK := AllArcs.cons ((hM 7 (by norm_num)).1 8 (by decide)) hK
  have hK := AllArcs.cons ((hM 8 (by norm_num)).1 2 (by decide)) hK
  have hK := AllArcs.cons ((hM 8 (by norm_num)).1 3 (by decide)) hK
  have hK := AllArcs.cons ((hM 9 (by norm_num)).1 0 (by decide)) hK
  have hK := AllArcs.cons ((hM 9 (by norm_num)).1 4 (by decide)) hK
  have hK := AllArcs.cons ((hM 10 (by norm_num)).1 0 (by decide)) hK
  have hK := AllArcs.cons ((hM 10 (by norm_num)).1 1 (by decide)) hK
  obtain ⟨x9, hx9, hxa9, hxb9⟩ := extra _ 0 4 (hM 9 (by norm_num)).2.2
  have hr9 := (hM 9 (by norm_num)).2.1 x9 hx9
  rcases (show x9 = 1 ∨ x9 = 2 ∨ x9 = 3 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 ∨ x9 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hK := AllArcs.cons hx9 hK
  ·
    exact lf hK [0, 2, 4, 5, 6, 10] [1, 3, 7, 8, 9] (by decide)
  ·
    obtain ⟨x8, hx8, hxa8, hxb8⟩ := extra _ 2 3 (hM 8 (by norm_num)).2.2
    have hr8 := (hM 8 (by norm_num)).2.1 x8 hx8
    rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx8 hK
    ·
      exact lf hK [0, 1, 4, 5, 6, 7, 8, 10] [2, 3, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 6, 7, 8, 10] [2, 3, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 6, 7, 8, 10] [2, 3, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 6, 7, 8, 10] [2, 3, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 6, 7, 8, 10] [2, 3, 9] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 6, 7, 8, 10] [2, 3, 9] (by decide)
    ·
      obtain ⟨x3, hx3, hxa3, hxb3⟩ := extra _ 4 9 (hM 3 (by norm_num)).2.2
      have hr3 := (hM 3 (by norm_num)).2.1 x3 hx3
      rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx3 hK
      ·
        obtain ⟨x6, hx6, hxa6, hxb6⟩ := extra _ 1 2 (hM 6 (by norm_num)).2.2
        have hr6 := (hM 6 (by norm_num)).2.1 x6 hx6
        rcases (show x6 = 0 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 ∨ x6 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx6 hK
        ·
          exact lf hK [0, 4, 5, 6, 10] [2, 3, 9] (by decide)
        ·
          obtain ⟨x5, hx5, hxa5, hxb5⟩ := extra _ 1 6 (hM 5 (by norm_num)).2.2
          have hr5 := (hM 5 (by norm_num)).2.1 x5 hx5
          rcases (show x5 = 0 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 ∨ x5 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx5 hK
          ·
            exact lf hK [0, 4, 5, 10] [2, 3, 9] (by decide)
          ·
            obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 2 8 (hM 7 (by norm_num)).2.2
            have hr7 := (hM 7 (by norm_num)).2.1 x7 hx7
            rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 9 ∨ x7 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals have hK := AllArcs.cons hx7 hK
            ·
              exact lf hK [0, 1, 4, 5, 6, 7, 10] [2, 3, 9] (by decide)
            ·
              exact lf hK [0, 1, 4, 5, 6, 7, 10] [2, 3, 9] (by decide)
            ·
              obtain ⟨x0, hx0, hxa0, hxb0⟩ := extra _ 1 5 (hM 0 (by norm_num)).2.2
              have hr0 := (hM 0 (by norm_num)).2.1 x0 hx0
              rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 6 ∨ x0 = 7 ∨ x0 = 8 ∨ x0 = 9 ∨ x0 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals have hK := AllArcs.cons hx0 hK
              ·
                exact sub0 M hM hK
              ·
                exact sub1 M hM hK
              ·
                exact lf hK [0, 4, 10] [2, 3, 9] (by decide)
              ·
                exact sub2 M hM hK
              ·
                exact lf hK [0, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
              ·
                exact lf hK [0, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
              ·
                exact lf hK [0, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
              ·
                exact lf hK [0, 4, 10] [2, 3, 9] (by decide)
            ·
              exact lf hK [0, 1, 4, 5, 6, 7, 10] [2, 3, 9] (by decide)
            ·
              exact lf hK [0, 1, 4, 5, 6, 7, 10] [2, 3, 9] (by decide)
            ·
              exact lf hK [0, 1, 4, 5, 6, 7, 10] [2, 3, 9] (by decide)
            ·
              exact sub3 M hM hK
            ·
              exact lf hK [0, 1, 4, 5, 6, 7, 10] [2, 3, 9] (by decide)
          ·
            obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 2 8 (hM 7 (by norm_num)).2.2
            have hr7 := (hM 7 (by norm_num)).2.1 x7 hx7
            rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 9 ∨ x7 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals have hK := AllArcs.cons hx7 hK
            ·
              exact lf hK [0, 1, 4, 5, 6, 7, 10] [2, 3, 9] (by decide)
            ·
              exact lf hK [0, 1, 4, 5, 6, 7, 10] [2, 3, 9] (by decide)
            ·
              obtain ⟨x0, hx0, hxa0, hxb0⟩ := extra _ 1 5 (hM 0 (by norm_num)).2.2
              have hr0 := (hM 0 (by norm_num)).2.1 x0 hx0
              rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 6 ∨ x0 = 7 ∨ x0 = 8 ∨ x0 = 9 ∨ x0 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals have hK := AllArcs.cons hx0 hK
              ·
                exact sub4 M hM hK
              ·
                exact sub5 M hM hK
              ·
                exact lf hK [0, 4, 10] [2, 3, 9] (by decide)
              ·
                exact sub6 M hM hK
              ·
                exact lf hK [0, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
              ·
                exact lf hK [0, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
              ·
                exact lf hK [0, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
              ·
                exact lf hK [0, 4, 10] [2, 3, 9] (by decide)
            ·
              exact lf hK [0, 1, 4, 5, 6, 7, 10] [2, 3, 9] (by decide)
            ·
              exact lf hK [0, 1, 4, 5, 6, 7, 10] [2, 3, 9] (by decide)
            ·
              exact lf hK [0, 1, 4, 5, 6, 7, 10] [2, 3, 9] (by decide)
            ·
              exact sub7 M hM hK
            ·
              exact lf hK [0, 1, 4, 5, 6, 7, 10] [2, 3, 9] (by decide)
          ·
            exact lf hK [0, 4, 5, 10] [2, 3, 9] (by decide)
          ·
            exact lf hK [0, 5, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 5, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 5, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 4, 5, 10] [2, 3, 9] (by decide)
        ·
          exact lf hK [0, 4, 5, 6, 10] [2, 3, 9] (by decide)
        ·
          exact lf hK [0, 4, 5, 6, 10] [2, 3, 9] (by decide)
        ·
          exact lf hK [0, 5, 6, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 5, 6, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 5, 6, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
        ·
          exact lf hK [0, 4, 5, 6, 10] [2, 3, 9] (by decide)
      ·
        exact lf hK [0, 2, 4, 5, 6, 9, 10] [1, 3, 7, 8] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 6, 7, 8, 9, 10] [2, 3] (by decide)
      ·
        exact lf hK [0, 1, 4, 7, 8, 9, 10] [2, 3, 5, 6] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 7, 8, 9, 10] [2, 3, 6] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 5, 6, 9, 10] [3, 7, 8] (by decide)
      ·
        exact lf hK [0, 1, 2, 4, 5, 6, 7, 9, 10] [3, 8] (by decide)
      ·
        exact lf hK [0, 2, 4, 5, 6, 9] [1, 3, 7, 8, 10] (by decide)
    ·
      exact lf hK [0, 1, 4, 5, 6, 7, 8, 10] [2, 3, 9] (by decide)
  ·
    exact lf hK [0, 1, 2, 4, 5, 6, 7, 8, 10] [3, 9] (by decide)
  ·
    obtain ⟨x6, hx6, hxa6, hxb6⟩ := extra _ 1 2 (hM 6 (by norm_num)).2.2
    have hr6 := (hM 6 (by norm_num)).2.1 x6 hx6
    rcases (show x6 = 0 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 ∨ x6 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx6 hK
    ·
      exact lf hK [0, 5, 6, 9] [1, 2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 4, 7, 8, 10] [3, 5, 6, 9] (by decide)
    ·
      obtain ⟨x0, hx0, hxa0, hxb0⟩ := extra _ 1 5 (hM 0 (by norm_num)).2.2
      have hr0 := (hM 0 (by norm_num)).2.1 x0 hx0
      rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 6 ∨ x0 = 7 ∨ x0 = 8 ∨ x0 = 9 ∨ x0 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx0 hK
      ·
        exact lf hK [0, 2, 4, 6, 10] [1, 3, 5, 7, 8, 9] (by decide)
      ·
        obtain ⟨x3, hx3, hxa3, hxb3⟩ := extra _ 4 9 (hM 3 (by norm_num)).2.2
        have hr3 := (hM 3 (by norm_num)).2.1 x3 hx3
        rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx3 hK
        ·
          obtain ⟨x5, hx5, hxa5, hxb5⟩ := extra _ 1 6 (hM 5 (by norm_num)).2.2
          have hr5 := (hM 5 (by norm_num)).2.1 x5 hx5
          rcases (show x5 = 0 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 ∨ x5 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx5 hK
          ·
            exact lf hK [0, 5, 9] [1, 2, 3, 4, 10] (by decide)
          ·
            obtain ⟨x8, hx8, hxa8, hxb8⟩ := extra _ 2 3 (hM 8 (by norm_num)).2.2
            have hr8 := (hM 8 (by norm_num)).2.1 x8 hx8
            rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals have hK := AllArcs.cons hx8 hK
            ·
              exact lf hK [0, 1, 4, 6, 7, 8, 10] [2, 3, 5, 9] (by decide)
            ·
              exact lf hK [0, 1, 4, 6, 7, 8, 10] [2, 3, 5, 9] (by decide)
            ·
              exact lf hK [0, 1, 4, 6, 7, 8, 10] [2, 3, 5, 9] (by decide)
            ·
              exact sub8 M hM hK
            ·
              exact lf hK [0, 1, 4, 6, 7, 8, 10] [2, 3, 5, 9] (by decide)
            ·
              exact lf hK [0, 1, 4, 6, 7, 8, 10] [2, 3, 5, 9] (by decide)
            ·
              exact sub9 M hM hK
            ·
              exact lf hK [0, 1, 4, 6, 7, 8, 10] [2, 3, 5, 9] (by decide)
          ·
            exact lf hK [0, 1, 2, 4, 6, 7, 8, 10] [3, 5, 9] (by decide)
          ·
            obtain ⟨x8, hx8, hxa8, hxb8⟩ := extra _ 2 3 (hM 8 (by norm_num)).2.2
            have hr8 := (hM 8 (by norm_num)).2.1 x8 hx8
            rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals have hK := AllArcs.cons hx8 hK
            ·
              exact lf hK [0, 1, 4, 7, 8, 10] [2, 3, 5, 6, 9] (by decide)
            ·
              exact lf hK [0, 1, 4, 7, 8, 10] [2, 3, 5, 6, 9] (by decide)
            ·
              exact lf hK [0, 1, 4, 7, 8, 10] [2, 3, 5, 6, 9] (by decide)
            ·
              exact sub10 M hM hK
            ·
              exact sub11 M hM hK
            ·
              exact lf hK [0, 1, 4, 7, 8, 10] [2, 3, 5, 6, 9] (by decide)
            ·
              exact sub12 M hM hK
            ·
              exact lf hK [0, 1, 4, 7, 8, 10] [2, 3, 5, 6, 9] (by decide)
          ·
            exact lf hK [0, 1, 2, 4, 6, 10] [3, 5, 7, 8, 9] (by decide)
          ·
            exact lf hK [0, 1, 2, 4, 6, 7, 10] [3, 5, 8, 9] (by decide)
          ·
            exact lf hK [0, 1, 2, 4, 6, 7, 8, 10] [3, 5, 9] (by decide)
          ·
            exact sub13 M hM hK
        ·
          exact lf hK [0, 4, 5, 6, 9, 10] [1, 2, 3] (by decide)
        ·
          exact lf hK [0, 4, 5, 6, 9, 10] [2, 3] (by decide)
        ·
          obtain ⟨x8, hx8, hxa8, hxb8⟩ := extra _ 2 3 (hM 8 (by norm_num)).2.2
          have hr8 := (hM 8 (by norm_num)).2.1 x8 hx8
          rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx8 hK
          ·
            exact lf hK [0, 1, 4, 7, 8, 9, 10] [2, 3, 5, 6] (by decide)
          ·
            exact lf hK [0, 1, 4, 7, 8, 9, 10] [2, 3, 5, 6] (by decide)
          ·
            exact lf hK [0, 1, 4, 7, 8, 9, 10] [2, 3, 5, 6] (by decide)
          ·
            obtain ⟨x5, hx5, hxa5, hxb5⟩ := extra _ 1 6 (hM 5 (by norm_num)).2.2
            have hr5 := (hM 5 (by norm_num)).2.1 x5 hx5
            rcases (show x5 = 0 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 ∨ x5 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals have hK := AllArcs.cons hx5 hK
            ·
              exact lf hK [0, 5, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
            ·
              exact sub14 M hM hK
            ·
              exact lf hK [0, 1, 2, 4, 6, 7, 8, 9, 10] [3, 5] (by decide)
            ·
              exact sub15 M hM hK
            ·
              exact lf hK [0, 1, 2, 4, 6, 9, 10] [3, 5, 7, 8] (by decide)
            ·
              exact lf hK [0, 1, 2, 4, 6, 7, 9, 10] [3, 5, 8] (by decide)
            ·
              exact lf hK [0, 1, 2, 4, 6, 7, 8, 10] [3, 5, 9] (by decide)
            ·
              exact sub16 M hM hK
          ·
            exact sub17 M hM hK
          ·
            exact lf hK [0, 1, 4, 7, 8, 9, 10] [2, 3, 5, 6] (by decide)
          ·
            exact lf hK [0, 1, 4, 7, 8, 9, 10] [2, 3, 5, 6] (by decide)
          ·
            exact lf hK [0, 1, 4, 7, 8, 9, 10] [2, 3, 5, 6] (by decide)
        ·
          exact sub18 M hM hK
        ·
          exact lf hK [0, 4, 5, 6, 9, 10] [2, 3, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 4, 5, 6, 7, 9, 10] [3, 8] (by decide)
        ·
          exact lf hK [0, 4, 5, 6, 9] [1, 2, 3, 10] (by decide)
      ·
        exact lf hK [0, 4, 6, 10] [1, 2, 3, 5, 9] (by decide)
      ·
        exact lf hK [0, 4, 6, 10] [1, 2, 3, 5, 9] (by decide)
      ·
        exact sub19 M hM hK
      ·
        exact sub20 M hM hK
      ·
        exact lf hK [0, 9] [1, 2, 3, 4, 10] (by decide)
      ·
        exact lf hK [0, 4, 6, 10] [1, 2, 3, 5, 9] (by decide)
    ·
      exact lf hK [0, 1, 2, 4, 7, 8, 10] [3, 5, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 2, 4, 10] [3, 5, 6, 7, 8, 9] (by decide)
    ·
      exact lf hK [0, 1, 2, 4, 7, 10] [3, 5, 6, 8, 9] (by decide)
    ·
      exact lf hK [0, 1, 2, 4, 7, 8, 10] [3, 5, 6, 9] (by decide)
    ·
      exact sub21 M hM hK
  ·
    obtain ⟨x6, hx6, hxa6, hxb6⟩ := extra _ 1 2 (hM 6 (by norm_num)).2.2
    have hr6 := (hM 6 (by norm_num)).2.1 x6 hx6
    rcases (show x6 = 0 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 ∨ x6 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have hK := AllArcs.cons hx6 hK
    ·
      exact lf hK [0, 5, 6, 9] [1, 2, 3, 4, 10] (by decide)
    ·
      exact lf hK [0, 1, 2, 4, 5, 7, 8, 10] [3, 6, 9] (by decide)
    ·
      obtain ⟨x8, hx8, hxa8, hxb8⟩ := extra _ 2 3 (hM 8 (by norm_num)).2.2
      have hr8 := (hM 8 (by norm_num)).2.1 x8 hx8
      rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 ∨ x8 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals have hK := AllArcs.cons hx8 hK
      ·
        exact lf hK [0, 1, 4, 5, 7, 8, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 7, 8, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 7, 8, 10] [2, 3, 6, 9] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 7, 8, 10] [2, 3, 6, 9] (by decide)
      ·
        obtain ⟨x3, hx3, hxa3, hxb3⟩ := extra _ 4 9 (hM 3 (by norm_num)).2.2
        have hr3 := (hM 3 (by norm_num)).2.1 x3 hx3
        rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx3 hK
        ·
          obtain ⟨x5, hx5, hxa5, hxb5⟩ := extra _ 1 6 (hM 5 (by norm_num)).2.2
          have hr5 := (hM 5 (by norm_num)).2.1 x5 hx5
          rcases (show x5 = 0 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 ∨ x5 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx5 hK
          ·
            exact lf hK [0, 4, 5, 10] [2, 3, 6, 9] (by decide)
          ·
            exact lf hK [0, 2, 4, 5, 10] [1, 3, 6, 7, 8, 9] (by decide)
          ·
            obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 2 8 (hM 7 (by norm_num)).2.2
            have hr7 := (hM 7 (by norm_num)).2.1 x7 hx7
            rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 9 ∨ x7 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals have hK := AllArcs.cons hx7 hK
            ·
              exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
            ·
              exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
            ·
              exact sub22 M hM hK
            ·
              exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
            ·
              exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
            ·
              exact sub23 M hM hK
            ·
              exact sub24 M hM hK
            ·
              exact lf hK [0, 1, 4, 5, 7, 10] [2, 3, 6, 9] (by decide)
          ·
            exact lf hK [0, 4, 5, 10] [2, 3, 6, 9] (by decide)
          ·
            exact sub25 M hM hK
          ·
            exact sub26 M hM hK
          ·
            exact lf hK [0, 5, 9] [1, 2, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 4, 5, 10] [2, 3, 6, 9] (by decide)
        ·
          exact lf hK [0, 4, 5, 6, 7, 8, 9, 10] [1, 2, 3] (by decide)
        ·
          exact lf hK [0, 1, 4, 5, 6, 7, 8, 9, 10] [2, 3] (by decide)
        ·
          exact sub27 M hM hK
        ·
          obtain ⟨x7, hx7, hxa7, hxb7⟩ := extra _ 2 8 (hM 7 (by norm_num)).2.2
          have hr7 := (hM 7 (by norm_num)).2.1 x7 hx7
          rcases (show x7 = 0 ∨ x7 = 1 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 9 ∨ x7 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx7 hK
          ·
            exact lf hK [0, 1, 4, 5, 7, 9, 10] [2, 3, 6] (by decide)
          ·
            exact lf hK [0, 1, 4, 5, 7, 9, 10] [2, 3, 6] (by decide)
          ·
            obtain ⟨x5, hx5, hxa5, hxb5⟩ := extra _ 1 6 (hM 5 (by norm_num)).2.2
            have hr5 := (hM 5 (by norm_num)).2.1 x5 hx5
            rcases (show x5 = 0 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 ∨ x5 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals have hK := AllArcs.cons hx5 hK
            ·
              exact lf hK [0, 4, 5, 9, 10] [2, 3, 6] (by decide)
            ·
              exact lf hK [0, 2, 4, 5, 8, 9, 10] [1, 3, 6, 7] (by decide)
            ·
              obtain ⟨x0, hx0, hxa0, hxb0⟩ := extra _ 1 5 (hM 0 (by norm_num)).2.2
              have hr0 := (hM 0 (by norm_num)).2.1 x0 hx0
              rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 6 ∨ x0 = 7 ∨ x0 = 8 ∨ x0 = 9 ∨ x0 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals have hK := AllArcs.cons hx0 hK
              ·
                exact lf hK [0, 2, 4, 8, 9, 10] [1, 3, 6, 7] (by decide)
              ·
                exact sub28 M hM hK
              ·
                exact lf hK [0, 4, 9, 10] [2, 3, 6] (by decide)
              ·
                exact sub29 M hM hK
              ·
                exact sub30 M hM hK
              ·
                exact lf hK [0, 2, 4, 8, 9, 10] [1, 3, 6, 7] (by decide)
              ·
                exact lf hK [0, 4, 9, 10] [2, 3, 6] (by decide)
              ·
                exact lf hK [0, 4, 9, 10] [2, 3, 6] (by decide)
            ·
              exact lf hK [0, 4, 5, 9, 10] [2, 3, 6] (by decide)
            ·
              exact sub31 M hM hK
            ·
              exact lf hK [0, 2, 4, 5, 8, 9, 10] [1, 3, 6, 7] (by decide)
            ·
              exact lf hK [0, 4, 5, 9, 10] [2, 3, 6] (by decide)
            ·
              exact lf hK [0, 4, 5, 9, 10] [2, 3, 6] (by decide)
          ·
            exact lf hK [0, 1, 4, 5, 7, 9, 10] [2, 3, 6] (by decide)
          ·
            exact lf hK [0, 1, 4, 5, 7, 9, 10] [2, 3, 6] (by decide)
          ·
            exact sub32 M hM hK
          ·
            exact lf hK [0, 1, 4, 5, 7, 9, 10] [2, 3, 6] (by decide)
          ·
            exact lf hK [0, 1, 4, 5, 7, 9, 10] [2, 3, 6] (by decide)
        ·
          exact lf hK [0, 4, 5, 6, 8, 9, 10] [2, 3, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 4, 5, 6, 7, 9, 10] [3, 8] (by decide)
        ·
          exact lf hK [0, 4, 5, 6, 7, 8, 9] [1, 2, 3, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 7, 8, 10] [2, 3, 6, 9] (by decide)
      ·
        obtain ⟨x3, hx3, hxa3, hxb3⟩ := extra _ 4 9 (hM 3 (by norm_num)).2.2
        have hr3 := (hM 3 (by norm_num)).2.1 x3 hx3
        rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals have hK := AllArcs.cons hx3 hK
        ·
          obtain ⟨x5, hx5, hxa5, hxb5⟩ := extra _ 1 6 (hM 5 (by norm_num)).2.2
          have hr5 := (hM 5 (by norm_num)).2.1 x5 hx5
          rcases (show x5 = 0 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 ∨ x5 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals have hK := AllArcs.cons hx5 hK
          ·
            exact lf hK [0, 4, 5, 10] [2, 3, 6, 9] (by decide)
          ·
            exact lf hK [0, 2, 4, 5, 10] [1, 3, 6, 7, 8, 9] (by decide)
          ·
            obtain ⟨x0, hx0, hxa0, hxb0⟩ := extra _ 1 5 (hM 0 (by norm_num)).2.2
            have hr0 := (hM 0 (by norm_num)).2.1 x0 hx0
            rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 6 ∨ x0 = 7 ∨ x0 = 8 ∨ x0 = 9 ∨ x0 = 10 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals have hK := AllArcs.cons hx0 hK
            ·
              exact lf hK [0, 2, 4, 10] [1, 3, 6, 7, 8, 9] (by decide)
            ·
              exact sub33 M hM hK
            ·
              exact lf hK [0, 4, 10] [2, 3, 6, 9] (by decide)
            ·
              exact sub34 M hM hK
            ·
              exact lf hK [0, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
            ·
              exact lf hK [0, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
            ·
              exact lf hK [0, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
            ·
              exact lf hK [0, 4, 10] [2, 3, 6, 9] (by decide)
          ·
            exact lf hK [0, 4, 5, 10] [2, 3, 6, 9] (by decide)
          ·
            exact lf hK [0, 5, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 5, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 5, 7, 8, 9] [1, 2, 3, 4, 10] (by decide)
          ·
            exact lf hK [0, 4, 5, 10] [2, 3, 6, 9] (by decide)
        ·
          exact lf hK [0, 4, 5, 6, 7, 8, 9, 10] [1, 2, 3] (by decide)
        ·
          exact lf hK [0, 1, 4, 5, 6, 7, 8, 9, 10] [2, 3] (by decide)
        ·
          exact lf hK [0, 1, 4, 7, 8, 9, 10] [2, 3, 5, 6] (by decide)
        ·
          exact lf hK [0, 1, 4, 5, 7, 8, 9, 10] [2, 3, 6] (by decide)
        ·
          exact lf hK [0, 4, 5, 6, 8, 9, 10] [2, 3, 7] (by decide)
        ·
          exact lf hK [0, 1, 2, 4, 5, 6, 7, 9, 10] [3, 8] (by decide)
        ·
          exact lf hK [0, 4, 5, 6, 7, 8, 9] [1, 2, 3, 10] (by decide)
      ·
        exact lf hK [0, 1, 4, 5, 7, 8, 10] [2, 3, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 2, 4, 7, 8, 10] [3, 5, 6, 9] (by decide)
    ·
      exact lf hK [0, 1, 2, 4, 5, 10] [3, 6, 7, 8, 9] (by decide)
    ·
      exact lf hK [0, 1, 2, 4, 5, 7, 10] [3, 6, 8, 9] (by decide)
    ·
      exact lf hK [0, 1, 2, 4, 5, 7, 8, 10] [3, 6, 9] (by decide)
    ·
      exact sub35 M hM hK
  ·
    exact lf hK [0, 1, 2, 4, 5, 6, 10] [3, 7, 8, 9] (by decide)
  ·
    exact lf hK [0, 1, 2, 4, 5, 6, 7, 10] [3, 8, 9] (by decide)
  ·
    exact lf hK [0, 2, 4, 5, 6] [1, 3, 7, 8, 9, 10] (by decide)

end PEqualNP.Outside.L_lib_28736_aux

theorem PEqualNP.Outside.L_lib_28736 : let N : List (List ℕ) := [[1, 5], [2, 7], [3, 4], [4, 9], [0, 10], [1, 6], [1, 2], [2, 8], [2, 3], [0, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 11 →
  (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_28736_aux.main M hM

