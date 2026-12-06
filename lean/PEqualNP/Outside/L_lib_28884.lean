import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28884_aux

def NN : List (List ℕ) := [[2, 6], [2, 3], [3, 6], [4, 7, 8], [5, 7, 8], [0, 9], [1, 7], [1, 8], [1, 9], [0, 1]]

theorem ext (l : List ℕ) (a b : ℕ) (h : 3 ≤ l.toFinset.card) : ∃ w ∈ l, w ≠ a ∧ w ≠ b := by
  by_contra hc
  push_neg at hc
  have hs : l.toFinset ⊆ {a, b} := by
    intro x hx
    rw [List.mem_toFinset] at hx
    by_cases hxa : x = a
    · simp [hxa]
    · simp [hc x hx hxa]
  have h1 := Finset.card_le_card hs
  have h2 : ({a, b} : Finset ℕ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  omega

theorem key (M : List (List ℕ)) (F S T : List ℕ) (E : List (ℕ × ℕ))
    (hN : ∀ v, v < 10 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (hE' : E.Forall (fun e => e.2 ∈ M.getD e.1 []))
    (hc : 0 ∈ S ∧ 1 ∈ T ∧
      (∀ v ∈ S, F.getD v 0 ∈ S ∧ v < 10 ∧ (F.getD v 0 ∈ NN.getD v [] ∨ (v, F.getD v 0) ∈ E)) ∧
      (∀ v ∈ T, F.getD v 0 ∈ T ∧ v < 10 ∧ (F.getD v 0 ∈ NN.getD v [] ∨ (v, F.getD v 0) ∈ E)) ∧
      (∀ v ∈ S, v ∉ T)) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 [] := List.forall_iff_forall_mem.mp hE'
  obtain ⟨h0, h1, hS, hT, hST⟩ := hc
  have step : ∀ v, v < 10 → (F.getD v 0 ∈ NN.getD v [] ∨ (v, F.getD v 0) ∈ E) →
      F.getD v 0 ∈ M.getD v [] := by
    intro v hv h
    rcases h with h | h
    · exact hN v hv _ h
    · exact hE _ h
  have iS : ∀ i, (fun v => F.getD v 0)^[i] 0 ∈ S := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hS _ ih).1
  have iT : ∀ i, (fun v => F.getD v 0)^[i] 1 ∈ T := by
    intro i
    induction i with
    | zero => exact h1
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hT _ ih).1
  refine ⟨fun i => (fun v => F.getD v 0)^[i] 0, fun i => (fun v => F.getD v 0)^[i] 1,
    rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    exact ⟨step _ (hS _ (iS i)).2.1 (hS _ (iS i)).2.2, step _ (hT _ (iT i)).2.1 (hT _ (iT i)).2.2⟩
  · intro i j h
    apply hST _ (iS i)
    have h' : (fun v => F.getD v 0)^[i] 0 = (fun v => F.getD v 0)^[j] 1 := h
    rw [h']
    exact iT j

end PEqualNP.Outside.L_lib_28884_aux

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_28884 : let N : List (List ℕ) := [[2, 6], [2, 3], [3, 6], [4, 7, 8], [5, 7, 8], [0, 9], [1, 7], [1, 8], [1, 9], [0, 1]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hlen hM
  have hN : ∀ v, v < 10 → ∀ w ∈ L_lib_28884_aux.NN.getD v [], w ∈ M.getD v [] :=
    fun v hv => (hM v hv).1
  obtain ⟨a0, h0, h0a, h0b⟩ := L_lib_28884_aux.ext _ 2 6 (hM 0 (by norm_num)).2.2
  obtain ⟨h0l, h0v⟩ := (hM 0 (by norm_num)).2.1 a0 h0
  obtain ⟨a1, h1, h1a, h1b⟩ := L_lib_28884_aux.ext _ 2 3 (hM 1 (by norm_num)).2.2
  obtain ⟨h1l, h1v⟩ := (hM 1 (by norm_num)).2.1 a1 h1
  obtain ⟨a2, h2, h2a, h2b⟩ := L_lib_28884_aux.ext _ 3 6 (hM 2 (by norm_num)).2.2
  obtain ⟨h2l, h2v⟩ := (hM 2 (by norm_num)).2.1 a2 h2
  obtain ⟨a5, h5, h5a, h5b⟩ := L_lib_28884_aux.ext _ 0 9 (hM 5 (by norm_num)).2.2
  obtain ⟨h5l, h5v⟩ := (hM 5 (by norm_num)).2.1 a5 h5
  obtain ⟨a6, h6, h6a, h6b⟩ := L_lib_28884_aux.ext _ 1 7 (hM 6 (by norm_num)).2.2
  obtain ⟨h6l, h6v⟩ := (hM 6 (by norm_num)).2.1 a6 h6
  obtain ⟨a7, h7, h7a, h7b⟩ := L_lib_28884_aux.ext _ 1 8 (hM 7 (by norm_num)).2.2
  obtain ⟨h7l, h7v⟩ := (hM 7 (by norm_num)).2.1 a7 h7
  obtain ⟨a8, h8, h8a, h8b⟩ := L_lib_28884_aux.ext _ 1 9 (hM 8 (by norm_num)).2.2
  obtain ⟨h8l, h8v⟩ := (hM 8 (by norm_num)).2.1 a8 h8
  obtain ⟨a9, h9, h9a, h9b⟩ := L_lib_28884_aux.ext _ 0 1 (hM 9 (by norm_num)).2.2
  obtain ⟨h9l, h9v⟩ := (hM 9 (by norm_num)).2.1 a9 h9
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : a0 = 1 ∨ a0 = 3 ∨ a0 = 4 ∨ a0 = 5 ∨ a0 = 7 ∨ a0 = 8 ∨ a0 = 9 := by omega
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : a2 = 0 ∨ a2 = 1 ∨ a2 = 4 ∨ a2 = 5 ∨ a2 = 7 ∨ a2 = 8 ∨ a2 = 9 := by omega
    · exact L_lib_28884_aux.key M [2, 3, 0, 4, 5, 9, 1, 1, 1, 1] [0, 2] [1, 3, 4, 5, 6, 7, 8, 9] [(2, 0)] hN h2 (by decide)
    · exact L_lib_28884_aux.key M [6, 2, 1, 0, 0, 0, 7, 8, 9, 0] [0, 6, 7, 8, 9] [1, 2] [(2, 1)] hN h2 (by decide)
    · exact L_lib_28884_aux.key M [2, 3, 4, 7, 5, 0, 1, 1, 1, 1] [0, 2, 4, 5] [1, 3, 6, 7, 8, 9] [(2, 4)] hN h2 (by decide)
    · exact L_lib_28884_aux.key M [2, 3, 5, 4, 7, 0, 1, 1, 1, 1] [0, 2, 5] [1, 3, 4, 6, 7, 8, 9] [(2, 5)] hN h2 (by decide)
    · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : a6 = 0 ∨ a6 = 2 ∨ a6 = 3 ∨ a6 = 4 ∨ a6 = 5 ∨ a6 = 8 ∨ a6 = 9 := by omega
      · exact L_lib_28884_aux.key M [6, 2, 3, 4, 5, 9, 0, 1, 1, 1] [0, 6] [1, 2, 3, 4, 5, 7, 8, 9] [(6, 0)] hN h6 (by decide)
      · exact L_lib_28884_aux.key M [2, 3, 6, 4, 5, 9, 2, 1, 1, 1] [0, 2, 6] [1, 3, 4, 5, 7, 8, 9] [(6, 2)] hN h6 (by decide)
      · exact L_lib_28884_aux.key M [6, 2, 7, 4, 5, 0, 3, 1, 1, 1] [0, 3, 4, 5, 6] [1, 2, 7, 8, 9] [(2, 7), (6, 3)] hN ⟨h2, h6⟩ (by decide)
      · exact L_lib_28884_aux.key M [6, 2, 3, 7, 5, 0, 4, 1, 1, 1] [0, 4, 5, 6] [1, 2, 3, 7, 8, 9] [(6, 4)] hN h6 (by decide)
      · exact L_lib_28884_aux.key M [6, 2, 3, 4, 7, 0, 5, 1, 1, 1] [0, 5, 6] [1, 2, 3, 4, 7, 8, 9] [(6, 5)] hN h6 (by decide)
      · exact L_lib_28884_aux.key M [6, 2, 3, 4, 7, 0, 8, 1, 9, 0] [0, 6, 8, 9] [1, 2, 3, 4, 7] [(6, 8)] hN h6 (by decide)
      · exact L_lib_28884_aux.key M [6, 2, 3, 4, 7, 0, 9, 1, 1, 0] [0, 6, 9] [1, 2, 3, 4, 7, 8] [(6, 9)] hN h6 (by decide)
    · exact L_lib_28884_aux.key M [2, 3, 8, 4, 7, 0, 1, 1, 9, 0] [0, 2, 8, 9] [1, 3, 4, 6, 7] [(2, 8)] hN h2 (by decide)
    · exact L_lib_28884_aux.key M [2, 3, 9, 4, 7, 0, 1, 1, 1, 0] [0, 2, 9] [1, 3, 4, 6, 7, 8] [(2, 9)] hN h2 (by decide)
  · exact L_lib_28884_aux.key M [3, 2, 6, 4, 5, 0, 1, 1, 1, 1] [0, 3, 4, 5] [1, 2, 6, 7, 8, 9] [(0, 3)] hN h0 (by decide)
  · exact L_lib_28884_aux.key M [4, 2, 3, 7, 5, 0, 1, 1, 1, 1] [0, 4, 5] [1, 2, 3, 6, 7, 8, 9] [(0, 4)] hN h0 (by decide)
  · exact L_lib_28884_aux.key M [5, 2, 3, 4, 7, 0, 1, 1, 1, 1] [0, 5] [1, 2, 3, 4, 6, 7, 8, 9] [(0, 5)] hN h0 (by decide)
  · exact L_lib_28884_aux.key M [7, 2, 6, 0, 0, 0, 1, 8, 9, 0] [0, 7, 8, 9] [1, 2, 6] [(0, 7)] hN h0 (by decide)
  · exact L_lib_28884_aux.key M [8, 2, 3, 4, 7, 0, 1, 1, 9, 0] [0, 8, 9] [1, 2, 3, 4, 6, 7] [(0, 8)] hN h0 (by decide)
  · exact L_lib_28884_aux.key M [9, 2, 3, 4, 7, 0, 1, 1, 1, 0] [0, 9] [1, 2, 3, 4, 6, 7, 8] [(0, 9)] hN h0 (by decide)
