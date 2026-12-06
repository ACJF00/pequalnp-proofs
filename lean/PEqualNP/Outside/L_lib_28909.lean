import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28909_aux

def Nd : List (List ℕ) := [[2, 6, 7], [3, 4, 5], [3, 6, 7], [4, 7], [5, 8], [0, 9], [1, 3, 7], [1, 8], [1, 9], [0, 1, 6, 7, 8]]

theorem extra (l : List ℕ) (a b : ℕ) (h : 3 ≤ l.toFinset.card) : ∃ w ∈ l, w ≠ a ∧ w ≠ b := by
  by_contra hc
  push_neg at hc
  have hsub : l.toFinset ⊆ {a, b} := by
    intro x hx
    rw [List.mem_toFinset] at hx
    by_cases hxa : x = a
    · simp [hxa]
    · simp [hc x hx hxa]
  have h1 := Finset.card_le_card hsub
  have h2 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

theorem key (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ Nd.getD v [], w ∈ M.getD v [])
    (X : List (ℕ × ℕ)) (hX : ∀ e ∈ X, e.2 ∈ M.getD e.1 []) (F S T : List ℕ)
    (hc : 0 ∈ S ∧ 1 ∈ T ∧ (∀ v ∈ S, F.getD v 0 ∈ S) ∧ (∀ v ∈ T, F.getD v 0 ∈ T) ∧
      (∀ v ∈ S, v ∉ T) ∧
      ∀ v ∈ S ++ T, v < 10 ∧ (F.getD v 0 ∈ Nd.getD v [] ∨ (v, F.getD v 0) ∈ X)) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨h0, h1, hS, hT, hd, hE⟩ := hc
  have hM' : ∀ v ∈ S ++ T, F.getD v 0 ∈ M.getD v [] := by
    intro v hv
    obtain ⟨hv10, h | h⟩ := hE v hv
    · exact hN v hv10 _ h
    · exact hX _ h
  have pS : ∀ i, (fun v => F.getD v 0)^[i] 0 ∈ S := by
    intro i
    induction i with
    | zero => simpa using h0
    | succ n ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  have qT : ∀ i, (fun v => F.getD v 0)^[i] 1 ∈ T := by
    intro i
    induction i with
    | zero => simpa using h1
    | succ n ih => rw [Function.iterate_succ_apply']; exact hT _ ih
  refine ⟨fun i => (fun v => F.getD v 0)^[i] 0, fun i => (fun v => F.getD v 0)^[i] 1,
    rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j h => ?_⟩
  · show (fun v => F.getD v 0)^[i + 1] 0 ∈ _
    rw [Function.iterate_succ_apply']
    exact hM' _ (List.mem_append_left _ (pS i))
  · show (fun v => F.getD v 0)^[i + 1] 1 ∈ _
    rw [Function.iterate_succ_apply']
    exact hM' _ (List.mem_append_right _ (qT i))
  · have h' : (fun v => F.getD v 0)^[i] 0 = (fun v => F.getD v 0)^[j] 1 := h
    apply hd _ (pS i)
    rw [h']
    exact qT j

end PEqualNP.Outside.L_lib_28909_aux

open PEqualNP.Outside.L_lib_28909_aux in
theorem PEqualNP.Outside.L_lib_28909 : let N : List (List ℕ) := [[2, 6, 7], [3, 4, 5], [3, 6, 7], [4, 7], [5, 8], [0, 9], [1, 3, 7], [1, 8], [1, 9], [0, 1, 6, 7, 8]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ hM
  have hN : ∀ v, v < 10 → ∀ w ∈ Nd.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  obtain ⟨w3, h3, a3, b3⟩ := extra _ 4 7 (hM 3 (by norm_num)).2.2
  obtain ⟨w4, h4, a4, b4⟩ := extra _ 5 8 (hM 4 (by norm_num)).2.2
  obtain ⟨w5, h5, a5, b5⟩ := extra _ 0 9 (hM 5 (by norm_num)).2.2
  have c3 := (hM 3 (by norm_num)).2.1 w3 h3
  have c4 := (hM 4 (by norm_num)).2.1 w4 h4
  have c5 := (hM 5 (by norm_num)).2.1 w5 h5
  rcases (show w3 = 0 ∨ w3 = 1 ∨ w3 = 2 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 8 ∨ w3 = 9 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact key M hN [(3, 0)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h3; cases he) [2, 4, 3, 0, 5, 9, 1, 1, 1, 1] [0, 2, 3] [1, 4, 5, 6, 7, 8, 9] (by decide)
  · exact key M hN [(3, 1)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h3; cases he) [7, 3, 3, 1, 0, 0, 1, 8, 9, 0] [0, 7, 8, 9] [1, 2, 3, 6] (by decide)
  · exact key M hN [(3, 2)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h3; cases he) [2, 4, 3, 2, 5, 9, 1, 1, 1, 1] [0, 2, 3] [1, 4, 5, 6, 7, 8, 9] (by decide)
  · exact key M hN [(3, 5)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h3; cases he) [2, 4, 3, 5, 8, 0, 1, 1, 1, 1] [0, 2, 3, 5] [1, 4, 6, 7, 8, 9] (by decide)
  · exact key M hN [(3, 6)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h3; cases he) [6, 4, 7, 6, 5, 9, 3, 1, 1, 1] [0, 3, 6] [1, 2, 4, 5, 7, 8, 9] (by decide)
  · rcases (show w4 = 0 ∨ w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 9 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact key M hN [(4, 0)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h4; cases he) [2, 5, 3, 4, 0, 9, 1, 1, 1, 1] [0, 2, 3, 4] [1, 5, 6, 7, 8, 9] (by decide)
    · exact key M hN [(3, 8), (4, 1)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h3; rcases List.mem_cons.1 he with rfl | he; exact h4; cases he) [2, 4, 3, 8, 1, 0, 1, 1, 9, 0] [0, 2, 3, 8, 9] [1, 4, 6, 7] (by decide)
    · exact key M hN [(4, 2)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h4; cases he) [2, 5, 3, 4, 2, 9, 1, 1, 1, 1] [0, 2, 3, 4] [1, 5, 6, 7, 8, 9] (by decide)
    · exact key M hN [(4, 3)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h4; cases he) [2, 5, 3, 4, 3, 9, 1, 1, 1, 1] [0, 2, 3, 4] [1, 5, 6, 7, 8, 9] (by decide)
    · exact key M hN [(4, 6)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h4; cases he) [6, 5, 7, 4, 6, 9, 3, 1, 1, 1] [0, 3, 4, 6] [1, 2, 5, 7, 8, 9] (by decide)
    · exact key M hN [(3, 8), (4, 7)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h3; rcases List.mem_cons.1 he with rfl | he; exact h4; cases he) [2, 4, 3, 8, 7, 0, 1, 1, 9, 0] [0, 2, 3, 8, 9] [1, 4, 6, 7] (by decide)
    · rcases (show w5 = 1 ∨ w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 6 ∨ w5 = 7 ∨ w5 = 8 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact key M hN [(4, 9), (5, 1)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h4; rcases List.mem_cons.1 he with rfl | he; exact h5; cases he) [2, 5, 3, 4, 9, 1, 1, 1, 1, 0] [0, 2, 3, 4, 9] [1, 5, 6, 7, 8] (by decide)
      · exact key M hN [(4, 9), (5, 2)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h4; rcases List.mem_cons.1 he with rfl | he; exact h5; cases he) [6, 5, 7, 4, 9, 2, 3, 1, 1, 0] [0, 3, 4, 6, 9] [1, 2, 5, 7, 8] (by decide)
      · exact key M hN [(5, 3)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h5; cases he) [7, 3, 3, 4, 5, 3, 1, 8, 9, 0] [0, 7, 8, 9] [1, 2, 3, 4, 5, 6] (by decide)
      · exact key M hN [(3, 8), (5, 4)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h3; rcases List.mem_cons.1 he with rfl | he; exact h5; cases he) [2, 4, 3, 8, 5, 4, 1, 1, 9, 0] [0, 2, 3, 8, 9] [1, 4, 5, 6, 7] (by decide)
      · exact key M hN [(4, 9), (5, 6)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h4; rcases List.mem_cons.1 he with rfl | he; exact h5; cases he) [2, 5, 3, 4, 9, 6, 1, 1, 1, 0] [0, 2, 3, 4, 9] [1, 5, 6, 7, 8] (by decide)
      · exact key M hN [(4, 9), (5, 7)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h4; rcases List.mem_cons.1 he with rfl | he; exact h5; cases he) [2, 5, 3, 4, 9, 7, 1, 1, 1, 0] [0, 2, 3, 4, 9] [1, 5, 6, 7, 8] (by decide)
      · exact key M hN [(4, 9), (5, 8)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h4; rcases List.mem_cons.1 he with rfl | he; exact h5; cases he) [2, 5, 3, 4, 9, 8, 1, 1, 1, 0] [0, 2, 3, 4, 9] [1, 5, 6, 7, 8] (by decide)
  · exact key M hN [(3, 9)] (by intro e he; rcases List.mem_cons.1 he with rfl | he; exact h3; cases he) [2, 4, 3, 9, 8, 0, 1, 1, 1, 0] [0, 2, 3, 9] [1, 4, 6, 7, 8] (by decide)
