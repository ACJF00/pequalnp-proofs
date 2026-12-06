import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28973_aux

def NL : List (List ℕ) := [[5, 6], [2, 3], [7, 8], [0, 4], [0, 9], [1, 2, 6], [1, 2], [3, 4, 8], [3, 4], [0, 1]]

def ok (X : List (ℕ × ℕ)) (v w : ℕ) : Bool :=
  decide (v < 10) && (decide (w ∈ NL.getD v []) || decide ((v, w) ∈ X))

def check (X : List (ℕ × ℕ)) (A B F : List ℕ) : Bool :=
  decide (1 ∈ A) && decide (8 ∈ B) && A.all (fun a => decide (a ∉ B)) &&
  A.all (fun v => ok X v (F.getD v 0) && decide (F.getD v 0 ∈ A)) &&
  B.all (fun v => ok X v (F.getD v 0) && decide (F.getD v 0 ∈ B))

theorem extra (l : List ℕ) (a b : ℕ) (ha : a ∈ l) (hb : b ∈ l) (h3 : 3 ≤ l.toFinset.card) :
    ∃ x ∈ l, x ≠ a ∧ x ≠ b := by
  by_contra hc
  push_neg at hc
  have hs : l.toFinset ⊆ {a, b} := by
    intro x hx
    rw [List.mem_toFinset] at hx
    by_cases hxa : x = a
    · simp [hxa]
    · simp [hc x hx hxa]
  have := Finset.card_le_card hs
  have h2 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

theorem key (M : List (List ℕ)) (X : List (ℕ × ℕ)) (A B F : List ℕ)
    (hc : check X A B F = true)
    (hN : ∀ v, v < 10 → ∀ w ∈ NL.getD v [], w ∈ M.getD v [])
    (hX : ∀ e ∈ X, e.2 ∈ M.getD e.1 []) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h1, h8⟩, hd⟩, hA⟩, hB⟩ := hc
  have okm : ∀ v w, ok X v w = true → w ∈ M.getD v [] := by
    intro v w h
    simp only [ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hv, h | h⟩
    · exact hN v hv w h
    · exact hX (v, w) h
  let f : ℕ → ℕ := fun v => F.getD v 0
  have iA : ∀ i, f^[i] 1 ∈ A := by
    intro i
    induction i with
    | zero => exact h1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hA _ ih).2
  have iB : ∀ i, f^[i] 8 ∈ B := by
    intro i
    induction i with
    | zero => exact h8
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hB _ ih).2
  refine ⟨fun i => f^[i] 1, fun i => f^[i] 8, rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    constructor
    · exact okm _ _ (hA _ (iA i)).1
    · exact okm _ _ (hB _ (iB i)).1
  · intro i j heq
    have heq' : f^[i] 1 = f^[j] 8 := heq
    exact hd _ (iA i) (by rw [heq']; exact iB j)

end PEqualNP.Outside.L_lib_28973_aux

open PEqualNP.Outside.L_lib_28973_aux in
theorem PEqualNP.Outside.L_lib_28973 : let N : List (List ℕ) := [[5, 6], [2, 3], [7, 8], [0, 4], [0, 9], [1, 2, 6], [1, 2], [3, 4, 8], [3, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  have hN : ∀ v, v < 10 → ∀ w ∈ NL.getD v [], w ∈ M.getD v [] := fun v hv => (h v hv).1
  obtain ⟨x2, hx2, hx2a, hx2b⟩ := extra (M.getD 2 []) 7 8 (hN 2 (by norm_num) 7 (by decide)) (hN 2 (by norm_num) 8 (by decide)) (h 2 (by norm_num)).2.2
  have hx2c := (h 2 (by norm_num)).2.1 x2 hx2
  have hx2d : x2 = 0 ∨ x2 = 1 ∨ x2 = 3 ∨ x2 = 4 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 9 := by omega
  rcases hx2d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- x2 = 0
    obtain ⟨x0, hx0, hx0a, hx0b⟩ := extra (M.getD 0 []) 5 6 (hN 0 (by norm_num) 5 (by decide)) (hN 0 (by norm_num) 6 (by decide)) (h 0 (by norm_num)).2.2
    have hx0c := (h 0 (by norm_num)).2.1 x0 hx0
    have hx0d : x0 = 1 ∨ x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 7 ∨ x0 = 8 ∨ x0 = 9 := by omega
    rcases hx0d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- x0 = 1
      obtain ⟨x9, hx9, hx9a, hx9b⟩ := extra (M.getD 9 []) 0 1 (hN 9 (by norm_num) 0 (by decide)) (hN 9 (by norm_num) 1 (by decide)) (h 9 (by norm_num)).2.2
      have hx9c := (h 9 (by norm_num)).2.1 x9 hx9
      have hx9d : x9 = 2 ∨ x9 = 3 ∨ x9 = 4 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 := by omega
      rcases hx9d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- x9 = 2
        exact key M [(2, 0), (0, 1), (9, 2)] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] [1, 3, 7, 0, 9, 2, 2, 4, 4, 2] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 3
        exact key M [(2, 0), (0, 1), (9, 3)] [0, 1, 2] [3, 4, 7, 8, 9] [1, 2, 0, 4, 9, 0, 0, 3, 3, 3] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 4
        exact key M [(2, 0), (0, 1), (9, 4)] [0, 1, 2] [3, 4, 7, 8, 9] [1, 2, 0, 4, 9, 0, 0, 3, 3, 4] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 5
        exact key M [(2, 0), (0, 1), (9, 5)] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] [1, 3, 7, 0, 9, 2, 2, 4, 4, 5] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 6
        exact key M [(2, 0), (0, 1), (9, 6)] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] [1, 3, 7, 0, 9, 2, 2, 4, 4, 6] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 7
        exact key M [(2, 0), (0, 1), (9, 7)] [0, 1, 2] [3, 4, 7, 8, 9] [1, 2, 0, 4, 9, 0, 0, 3, 3, 7] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 8
        exact key M [(2, 0), (0, 1), (9, 8)] [0, 1, 2] [3, 4, 7, 8, 9] [1, 2, 0, 4, 9, 0, 0, 3, 3, 8] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
    · -- x0 = 2
      obtain ⟨x9, hx9, hx9a, hx9b⟩ := extra (M.getD 9 []) 0 1 (hN 9 (by norm_num) 0 (by decide)) (hN 9 (by norm_num) 1 (by decide)) (h 9 (by norm_num)).2.2
      have hx9c := (h 9 (by norm_num)).2.1 x9 hx9
      have hx9d : x9 = 2 ∨ x9 = 3 ∨ x9 = 4 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 := by omega
      rcases hx9d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- x9 = 2
        exact key M [(2, 0), (0, 2), (9, 2)] [0, 1, 3, 5] [2, 4, 6, 7, 8, 9] [5, 3, 7, 0, 9, 1, 2, 4, 4, 2] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 3
        exact key M [(2, 0), (0, 2), (9, 3)] [0, 1, 2] [3, 4, 7, 8, 9] [2, 2, 0, 4, 9, 0, 0, 3, 3, 3] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 4
        exact key M [(2, 0), (0, 2), (9, 4)] [0, 1, 2] [3, 4, 7, 8, 9] [2, 2, 0, 4, 9, 0, 0, 3, 3, 4] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 5
        exact key M [(2, 0), (0, 2), (9, 5)] [0, 1, 3, 6] [2, 4, 5, 7, 8, 9] [6, 3, 7, 0, 9, 2, 1, 4, 4, 5] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 6
        exact key M [(2, 0), (0, 2), (9, 6)] [0, 1, 3, 5] [2, 4, 6, 7, 8, 9] [5, 3, 7, 0, 9, 1, 2, 4, 4, 6] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 7
        exact key M [(2, 0), (0, 2), (9, 7)] [0, 1, 2] [3, 4, 7, 8, 9] [2, 2, 0, 4, 9, 0, 0, 3, 3, 7] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 8
        exact key M [(2, 0), (0, 2), (9, 8)] [0, 1, 2] [3, 4, 7, 8, 9] [2, 2, 0, 4, 9, 0, 0, 3, 3, 8] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
    · -- x0 = 3
      exact key M [(2, 0), (0, 3)] [1, 2, 4, 7, 9] [0, 3, 8] [3, 2, 7, 0, 9, 0, 0, 4, 3, 1] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x0 = 4
      obtain ⟨x3, hx3, hx3a, hx3b⟩ := extra (M.getD 3 []) 0 4 (hN 3 (by norm_num) 0 (by decide)) (hN 3 (by norm_num) 4 (by decide)) (h 3 (by norm_num)).2.2
      have hx3c := (h 3 (by norm_num)).2.1 x3 hx3
      have hx3d : x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 9 := by omega
      rcases hx3d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- x3 = 1
        exact key M [(2, 0), (0, 4), (3, 1)] [1, 3] [0, 2, 4, 5, 6, 7, 8, 9] [5, 3, 7, 1, 0, 2, 2, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x3 = 2
        exact key M [(2, 0), (0, 4), (3, 2)] [1, 2, 3, 7] [0, 4, 8, 9] [4, 2, 7, 2, 0, 0, 0, 3, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x3 = 5
        exact key M [(2, 0), (0, 4), (3, 5)] [1, 3, 5] [0, 2, 4, 6, 7, 8, 9] [6, 3, 7, 5, 0, 1, 2, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x3 = 6
        exact key M [(2, 0), (0, 4), (3, 6)] [1, 3, 6] [0, 2, 4, 5, 7, 8, 9] [5, 3, 7, 6, 0, 2, 1, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x3 = 7
        exact key M [(2, 0), (0, 4), (3, 7)] [0, 1, 2, 4] [3, 7, 8] [4, 2, 0, 7, 0, 0, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x3 = 8
        exact key M [(2, 0), (0, 4), (3, 8)] [0, 1, 2, 4] [3, 7, 8] [4, 2, 0, 8, 0, 0, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x3 = 9
        exact key M [(2, 0), (0, 4), (3, 9)] [1, 3, 9] [0, 2, 4, 5, 6, 7, 8] [5, 3, 7, 9, 0, 2, 2, 4, 4, 1] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
    · -- x0 = 7
      obtain ⟨x9, hx9, hx9a, hx9b⟩ := extra (M.getD 9 []) 0 1 (hN 9 (by norm_num) 0 (by decide)) (hN 9 (by norm_num) 1 (by decide)) (h 9 (by norm_num)).2.2
      have hx9c := (h 9 (by norm_num)).2.1 x9 hx9
      have hx9d : x9 = 2 ∨ x9 = 3 ∨ x9 = 4 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 := by omega
      rcases hx9d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- x9 = 2
        exact key M [(2, 0), (0, 7), (9, 2)] [0, 1, 3, 5] [2, 4, 6, 7, 8, 9] [5, 3, 7, 0, 9, 1, 2, 4, 4, 2] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 3
        exact key M [(2, 0), (0, 7), (9, 3)] [0, 1, 2, 5] [3, 4, 7, 8, 9] [5, 2, 0, 4, 9, 1, 0, 3, 3, 3] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 4
        exact key M [(2, 0), (0, 7), (9, 4)] [0, 1, 2, 5] [3, 4, 7, 8, 9] [5, 2, 0, 4, 9, 1, 0, 3, 3, 4] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 5
        exact key M [(2, 0), (0, 7), (9, 5)] [0, 1, 3, 6] [2, 4, 5, 7, 8, 9] [6, 3, 7, 0, 9, 2, 1, 4, 4, 5] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 6
        exact key M [(2, 0), (0, 7), (9, 6)] [0, 1, 3, 5] [2, 4, 6, 7, 8, 9] [5, 3, 7, 0, 9, 1, 2, 4, 4, 6] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 7
        exact key M [(2, 0), (0, 7), (9, 7)] [0, 1, 2, 5] [3, 4, 7, 8, 9] [5, 2, 0, 4, 9, 1, 0, 3, 3, 7] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 8
        exact key M [(2, 0), (0, 7), (9, 8)] [0, 1, 2, 5] [3, 4, 7, 8, 9] [5, 2, 0, 4, 9, 1, 0, 3, 3, 8] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
    · -- x0 = 8
      exact key M [(2, 0), (0, 8)] [1, 2, 4, 7, 9] [0, 3, 8] [8, 2, 7, 0, 9, 0, 0, 4, 3, 1] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x0 = 9
      obtain ⟨x3, hx3, hx3a, hx3b⟩ := extra (M.getD 3 []) 0 4 (hN 3 (by norm_num) 0 (by decide)) (hN 3 (by norm_num) 4 (by decide)) (h 3 (by norm_num)).2.2
      have hx3c := (h 3 (by norm_num)).2.1 x3 hx3
      have hx3d : x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 9 := by omega
      rcases hx3d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- x3 = 1
        exact key M [(2, 0), (0, 9), (3, 1)] [1, 3] [0, 2, 4, 5, 6, 7, 8, 9] [5, 3, 7, 1, 0, 2, 2, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x3 = 2
        exact key M [(2, 0), (0, 9), (3, 2)] [1, 2, 3, 7] [0, 4, 8, 9] [9, 2, 7, 2, 0, 0, 0, 3, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x3 = 5
        exact key M [(2, 0), (0, 9), (3, 5)] [1, 3, 5] [0, 2, 4, 6, 7, 8, 9] [6, 3, 7, 5, 0, 1, 2, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x3 = 6
        exact key M [(2, 0), (0, 9), (3, 6)] [1, 3, 6] [0, 2, 4, 5, 7, 8, 9] [5, 3, 7, 6, 0, 2, 1, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x3 = 7
        exact key M [(2, 0), (0, 9), (3, 7)] [0, 1, 2, 5] [3, 7, 8] [5, 2, 0, 7, 0, 1, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x3 = 8
        exact key M [(2, 0), (0, 9), (3, 8)] [0, 1, 2, 5] [3, 7, 8] [5, 2, 0, 8, 0, 1, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x3 = 9
        exact key M [(2, 0), (0, 9), (3, 9)] [1, 3, 9] [0, 2, 4, 5, 6, 7, 8] [5, 3, 7, 9, 0, 2, 2, 4, 4, 1] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
  · -- x2 = 1
    obtain ⟨x0, hx0, hx0a, hx0b⟩ := extra (M.getD 0 []) 5 6 (hN 0 (by norm_num) 5 (by decide)) (hN 0 (by norm_num) 6 (by decide)) (h 0 (by norm_num)).2.2
    have hx0c := (h 0 (by norm_num)).2.1 x0 hx0
    have hx0d : x0 = 1 ∨ x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 7 ∨ x0 = 8 ∨ x0 = 9 := by omega
    rcases hx0d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- x0 = 1
      obtain ⟨x6, hx6, hx6a, hx6b⟩ := extra (M.getD 6 []) 1 2 (hN 6 (by norm_num) 1 (by decide)) (hN 6 (by norm_num) 2 (by decide)) (h 6 (by norm_num)).2.2
      have hx6c := (h 6 (by norm_num)).2.1 x6 hx6
      have hx6d : x6 = 0 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 := by omega
      rcases hx6d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- x6 = 0
        exact key M [(2, 1), (0, 1), (6, 0)] [1, 2] [0, 3, 4, 5, 6, 7, 8, 9] [5, 2, 1, 0, 0, 6, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 3
        exact key M [(2, 1), (0, 1), (6, 3)] [1, 2] [0, 3, 4, 5, 6, 7, 8, 9] [5, 2, 1, 0, 0, 6, 3, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 4
        exact key M [(2, 1), (0, 1), (6, 4)] [1, 2] [0, 3, 4, 5, 6, 7, 8, 9] [5, 2, 1, 0, 0, 6, 4, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 5
        exact key M [(2, 1), (0, 1), (6, 5)] [1, 2] [0, 3, 4, 5, 6, 7, 8, 9] [5, 2, 1, 0, 0, 6, 5, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 7
        exact key M [(2, 1), (0, 1), (6, 7)] [1, 2] [0, 3, 4, 5, 6, 7, 8, 9] [5, 2, 1, 0, 0, 6, 7, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 8
        exact key M [(2, 1), (0, 1), (6, 8)] [1, 2] [0, 3, 4, 5, 6, 7, 8, 9] [5, 2, 1, 0, 0, 6, 8, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 9
        exact key M [(2, 1), (0, 1), (6, 9)] [1, 2] [0, 3, 4, 5, 6, 7, 8, 9] [5, 2, 1, 0, 0, 6, 9, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
    · -- x0 = 2
      obtain ⟨x6, hx6, hx6a, hx6b⟩ := extra (M.getD 6 []) 1 2 (hN 6 (by norm_num) 1 (by decide)) (hN 6 (by norm_num) 2 (by decide)) (h 6 (by norm_num)).2.2
      have hx6c := (h 6 (by norm_num)).2.1 x6 hx6
      have hx6d : x6 = 0 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 := by omega
      rcases hx6d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- x6 = 0
        exact key M [(2, 1), (0, 2), (6, 0)] [1, 2] [0, 3, 4, 5, 6, 7, 8, 9] [5, 2, 1, 0, 0, 6, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 3
        exact key M [(2, 1), (0, 2), (6, 3)] [1, 2] [0, 3, 4, 5, 6, 7, 8, 9] [5, 2, 1, 0, 0, 6, 3, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 4
        exact key M [(2, 1), (0, 2), (6, 4)] [1, 2] [0, 3, 4, 5, 6, 7, 8, 9] [5, 2, 1, 0, 0, 6, 4, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 5
        exact key M [(2, 1), (0, 2), (6, 5)] [1, 2] [0, 3, 4, 5, 6, 7, 8, 9] [5, 2, 1, 0, 0, 6, 5, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 7
        exact key M [(2, 1), (0, 2), (6, 7)] [1, 2] [0, 3, 4, 5, 6, 7, 8, 9] [5, 2, 1, 0, 0, 6, 7, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 8
        exact key M [(2, 1), (0, 2), (6, 8)] [1, 2] [0, 3, 4, 5, 6, 7, 8, 9] [5, 2, 1, 0, 0, 6, 8, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 9
        exact key M [(2, 1), (0, 2), (6, 9)] [1, 2] [0, 3, 4, 5, 6, 7, 8, 9] [5, 2, 1, 0, 0, 6, 9, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
    · -- x0 = 3
      exact key M [(2, 1), (0, 3)] [1, 2] [0, 3, 4, 7, 8, 9] [3, 2, 1, 0, 0, 0, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x0 = 4
      exact key M [(2, 1), (0, 4)] [1, 2] [0, 3, 4, 7, 8, 9] [4, 2, 1, 0, 0, 0, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x0 = 7
      exact key M [(2, 1), (0, 7)] [1, 2] [0, 3, 4, 7, 8, 9] [7, 2, 1, 0, 0, 0, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x0 = 8
      exact key M [(2, 1), (0, 8)] [1, 2] [0, 3, 4, 7, 8, 9] [8, 2, 1, 0, 0, 0, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x0 = 9
      exact key M [(2, 1), (0, 9)] [1, 2] [0, 3, 4, 7, 8, 9] [9, 2, 1, 0, 0, 0, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
  · -- x2 = 3
    obtain ⟨x3, hx3, hx3a, hx3b⟩ := extra (M.getD 3 []) 0 4 (hN 3 (by norm_num) 0 (by decide)) (hN 3 (by norm_num) 4 (by decide)) (h 3 (by norm_num)).2.2
    have hx3c := (h 3 (by norm_num)).2.1 x3 hx3
    have hx3d : x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 9 := by omega
    rcases hx3d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- x3 = 1
      exact key M [(2, 3), (3, 1)] [1, 3] [0, 2, 4, 5, 6, 7, 8, 9] [5, 3, 7, 1, 0, 2, 2, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x3 = 2
      obtain ⟨x6, hx6, hx6a, hx6b⟩ := extra (M.getD 6 []) 1 2 (hN 6 (by norm_num) 1 (by decide)) (hN 6 (by norm_num) 2 (by decide)) (h 6 (by norm_num)).2.2
      have hx6c := (h 6 (by norm_num)).2.1 x6 hx6
      have hx6d : x6 = 0 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 := by omega
      rcases hx6d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- x6 = 0
        exact key M [(2, 3), (3, 2), (6, 0)] [1, 2, 3] [0, 4, 5, 6, 7, 8, 9] [5, 2, 3, 2, 0, 6, 0, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 3
        exact key M [(2, 3), (3, 2), (6, 3)] [1, 2, 4, 7, 9] [0, 3, 5, 6, 8] [5, 2, 7, 0, 9, 6, 3, 4, 3, 1] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 4
        exact key M [(2, 3), (3, 2), (6, 4)] [1, 2, 3] [0, 4, 5, 6, 7, 8, 9] [5, 2, 3, 2, 0, 6, 4, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 5
        exact key M [(2, 3), (3, 2), (6, 5)] [1, 2, 3] [0, 4, 5, 6, 7, 8, 9] [5, 2, 3, 2, 0, 6, 5, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 7
        exact key M [(2, 3), (3, 2), (6, 7)] [1, 2, 3] [0, 4, 5, 6, 7, 8, 9] [5, 2, 3, 2, 0, 6, 7, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 8
        exact key M [(2, 3), (3, 2), (6, 8)] [1, 2, 3] [0, 4, 5, 6, 7, 8, 9] [5, 2, 3, 2, 0, 6, 8, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 9
        exact key M [(2, 3), (3, 2), (6, 9)] [1, 2, 3] [0, 4, 5, 6, 7, 8, 9] [5, 2, 3, 2, 0, 6, 9, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
    · -- x3 = 5
      exact key M [(2, 3), (3, 5)] [1, 3, 5] [0, 2, 4, 6, 7, 8, 9] [6, 3, 7, 5, 0, 1, 2, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x3 = 6
      exact key M [(2, 3), (3, 6)] [1, 3, 6] [0, 2, 4, 5, 7, 8, 9] [5, 3, 7, 6, 0, 2, 1, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x3 = 7
      exact key M [(2, 3), (3, 7)] [1, 3, 7] [0, 2, 4, 5, 6, 8, 9] [5, 3, 8, 7, 0, 2, 2, 3, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x3 = 8
      exact key M [(2, 3), (3, 8)] [0, 1, 2, 4, 5, 7] [3, 8] [5, 2, 7, 8, 0, 1, 0, 4, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x3 = 9
      exact key M [(2, 3), (3, 9)] [1, 3, 9] [0, 2, 4, 5, 6, 7, 8] [5, 3, 7, 9, 0, 2, 2, 4, 4, 1] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
  · -- x2 = 4
    obtain ⟨x3, hx3, hx3a, hx3b⟩ := extra (M.getD 3 []) 0 4 (hN 3 (by norm_num) 0 (by decide)) (hN 3 (by norm_num) 4 (by decide)) (h 3 (by norm_num)).2.2
    have hx3c := (h 3 (by norm_num)).2.1 x3 hx3
    have hx3d : x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 9 := by omega
    rcases hx3d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- x3 = 1
      exact key M [(2, 4), (3, 1)] [1, 3] [0, 2, 4, 5, 6, 7, 8, 9] [5, 3, 7, 1, 0, 2, 2, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x3 = 2
      obtain ⟨x6, hx6, hx6a, hx6b⟩ := extra (M.getD 6 []) 1 2 (hN 6 (by norm_num) 1 (by decide)) (hN 6 (by norm_num) 2 (by decide)) (h 6 (by norm_num)).2.2
      have hx6c := (h 6 (by norm_num)).2.1 x6 hx6
      have hx6d : x6 = 0 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 := by omega
      rcases hx6d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- x6 = 0
        exact key M [(2, 4), (3, 2), (6, 0)] [1, 2, 3, 7] [0, 4, 5, 6, 8, 9] [5, 2, 7, 2, 0, 6, 0, 3, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 3
        exact key M [(2, 4), (3, 2), (6, 3)] [1, 2, 4, 9] [0, 3, 5, 6, 7, 8] [5, 2, 4, 0, 9, 6, 3, 3, 3, 1] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 4
        exact key M [(2, 4), (3, 2), (6, 4)] [1, 2, 3, 7] [0, 4, 5, 6, 8, 9] [5, 2, 7, 2, 0, 6, 4, 3, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 5
        exact key M [(2, 4), (3, 2), (6, 5)] [1, 2, 3, 7] [0, 4, 5, 6, 8, 9] [5, 2, 7, 2, 0, 6, 5, 3, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 7
        exact key M [(2, 4), (3, 2), (6, 7)] [1, 2, 4, 9] [0, 3, 5, 6, 7, 8] [5, 2, 4, 0, 9, 6, 7, 3, 3, 1] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 8
        exact key M [(2, 4), (3, 2), (6, 8)] [1, 2, 3, 7] [0, 4, 5, 6, 8, 9] [5, 2, 7, 2, 0, 6, 8, 3, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 9
        exact key M [(2, 4), (3, 2), (6, 9)] [1, 2, 3, 7] [0, 4, 5, 6, 8, 9] [5, 2, 7, 2, 0, 6, 9, 3, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
    · -- x3 = 5
      exact key M [(2, 4), (3, 5)] [1, 3, 5] [0, 2, 4, 6, 7, 8, 9] [6, 3, 7, 5, 0, 1, 2, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x3 = 6
      exact key M [(2, 4), (3, 6)] [1, 3, 6] [0, 2, 4, 5, 7, 8, 9] [5, 3, 7, 6, 0, 2, 1, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x3 = 7
      exact key M [(2, 4), (3, 7)] [0, 1, 2, 4, 5] [3, 7, 8] [5, 2, 4, 7, 0, 1, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x3 = 8
      exact key M [(2, 4), (3, 8)] [0, 1, 2, 4, 5] [3, 7, 8] [5, 2, 4, 8, 0, 1, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x3 = 9
      exact key M [(2, 4), (3, 9)] [1, 3, 9] [0, 2, 4, 5, 6, 7, 8] [5, 3, 7, 9, 0, 2, 2, 4, 4, 1] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
  · -- x2 = 5
    obtain ⟨x0, hx0, hx0a, hx0b⟩ := extra (M.getD 0 []) 5 6 (hN 0 (by norm_num) 5 (by decide)) (hN 0 (by norm_num) 6 (by decide)) (h 0 (by norm_num)).2.2
    have hx0c := (h 0 (by norm_num)).2.1 x0 hx0
    have hx0d : x0 = 1 ∨ x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 7 ∨ x0 = 8 ∨ x0 = 9 := by omega
    rcases hx0d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- x0 = 1
      obtain ⟨x6, hx6, hx6a, hx6b⟩ := extra (M.getD 6 []) 1 2 (hN 6 (by norm_num) 1 (by decide)) (hN 6 (by norm_num) 2 (by decide)) (h 6 (by norm_num)).2.2
      have hx6c := (h 6 (by norm_num)).2.1 x6 hx6
      have hx6d : x6 = 0 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 := by omega
      rcases hx6d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- x6 = 0
        exact key M [(2, 5), (0, 1), (6, 0)] [1, 2, 5] [0, 3, 4, 6, 7, 8, 9] [6, 2, 5, 0, 0, 1, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 3
        exact key M [(2, 5), (0, 1), (6, 3)] [1, 2, 5] [0, 3, 4, 6, 7, 8, 9] [6, 2, 5, 0, 0, 1, 3, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 4
        exact key M [(2, 5), (0, 1), (6, 4)] [1, 2, 5] [0, 3, 4, 6, 7, 8, 9] [6, 2, 5, 0, 0, 1, 4, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 5
        exact key M [(2, 5), (0, 1), (6, 5)] [1, 2, 4, 7, 9] [0, 3, 5, 6, 8] [5, 2, 7, 0, 9, 6, 5, 4, 3, 1] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 7
        exact key M [(2, 5), (0, 1), (6, 7)] [1, 2, 5] [0, 3, 4, 6, 7, 8, 9] [6, 2, 5, 0, 0, 1, 7, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 8
        exact key M [(2, 5), (0, 1), (6, 8)] [1, 2, 5] [0, 3, 4, 6, 7, 8, 9] [6, 2, 5, 0, 0, 1, 8, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 9
        exact key M [(2, 5), (0, 1), (6, 9)] [1, 2, 5] [0, 3, 4, 6, 7, 8, 9] [6, 2, 5, 0, 0, 1, 9, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
    · -- x0 = 2
      obtain ⟨x6, hx6, hx6a, hx6b⟩ := extra (M.getD 6 []) 1 2 (hN 6 (by norm_num) 1 (by decide)) (hN 6 (by norm_num) 2 (by decide)) (h 6 (by norm_num)).2.2
      have hx6c := (h 6 (by norm_num)).2.1 x6 hx6
      have hx6d : x6 = 0 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 := by omega
      rcases hx6d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- x6 = 0
        exact key M [(2, 5), (0, 2), (6, 0)] [1, 2, 5] [0, 3, 4, 6, 7, 8, 9] [6, 2, 5, 0, 0, 1, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 3
        exact key M [(2, 5), (0, 2), (6, 3)] [1, 2, 5] [0, 3, 4, 6, 7, 8, 9] [6, 2, 5, 0, 0, 1, 3, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 4
        exact key M [(2, 5), (0, 2), (6, 4)] [1, 2, 5] [0, 3, 4, 6, 7, 8, 9] [6, 2, 5, 0, 0, 1, 4, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 5
        exact key M [(2, 5), (0, 2), (6, 5)] [1, 2, 4, 7, 9] [0, 3, 5, 6, 8] [5, 2, 7, 0, 9, 6, 5, 4, 3, 1] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 7
        exact key M [(2, 5), (0, 2), (6, 7)] [1, 2, 5] [0, 3, 4, 6, 7, 8, 9] [6, 2, 5, 0, 0, 1, 7, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 8
        exact key M [(2, 5), (0, 2), (6, 8)] [1, 2, 5] [0, 3, 4, 6, 7, 8, 9] [6, 2, 5, 0, 0, 1, 8, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 9
        exact key M [(2, 5), (0, 2), (6, 9)] [1, 2, 5] [0, 3, 4, 6, 7, 8, 9] [6, 2, 5, 0, 0, 1, 9, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
    · -- x0 = 3
      exact key M [(2, 5), (0, 3)] [1, 2, 5] [0, 3, 4, 7, 8, 9] [3, 2, 5, 0, 0, 1, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x0 = 4
      exact key M [(2, 5), (0, 4)] [1, 2, 5] [0, 3, 4, 7, 8, 9] [4, 2, 5, 0, 0, 1, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x0 = 7
      exact key M [(2, 5), (0, 7)] [1, 2, 5] [0, 3, 4, 7, 8, 9] [7, 2, 5, 0, 0, 1, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x0 = 8
      exact key M [(2, 5), (0, 8)] [1, 2, 5] [0, 3, 4, 7, 8, 9] [8, 2, 5, 0, 0, 1, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x0 = 9
      exact key M [(2, 5), (0, 9)] [1, 2, 5] [0, 3, 4, 7, 8, 9] [9, 2, 5, 0, 0, 1, 0, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
  · -- x2 = 6
    obtain ⟨x0, hx0, hx0a, hx0b⟩ := extra (M.getD 0 []) 5 6 (hN 0 (by norm_num) 5 (by decide)) (hN 0 (by norm_num) 6 (by decide)) (h 0 (by norm_num)).2.2
    have hx0c := (h 0 (by norm_num)).2.1 x0 hx0
    have hx0d : x0 = 1 ∨ x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 7 ∨ x0 = 8 ∨ x0 = 9 := by omega
    rcases hx0d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- x0 = 1
      obtain ⟨x9, hx9, hx9a, hx9b⟩ := extra (M.getD 9 []) 0 1 (hN 9 (by norm_num) 0 (by decide)) (hN 9 (by norm_num) 1 (by decide)) (h 9 (by norm_num)).2.2
      have hx9c := (h 9 (by norm_num)).2.1 x9 hx9
      have hx9d : x9 = 2 ∨ x9 = 3 ∨ x9 = 4 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 := by omega
      rcases hx9d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- x9 = 2
        exact key M [(2, 6), (0, 1), (9, 2)] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] [1, 3, 7, 0, 9, 2, 2, 4, 4, 2] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 3
        exact key M [(2, 6), (0, 1), (9, 3)] [1, 2, 6] [3, 4, 7, 8, 9] [0, 2, 6, 4, 9, 0, 1, 3, 3, 3] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 4
        exact key M [(2, 6), (0, 1), (9, 4)] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] [1, 3, 7, 0, 9, 2, 2, 4, 4, 4] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 5
        exact key M [(2, 6), (0, 1), (9, 5)] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] [1, 3, 7, 0, 9, 2, 2, 4, 4, 5] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 6
        exact key M [(2, 6), (0, 1), (9, 6)] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] [1, 3, 7, 0, 9, 2, 2, 4, 4, 6] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 7
        exact key M [(2, 6), (0, 1), (9, 7)] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] [1, 3, 7, 0, 9, 2, 2, 4, 4, 7] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 8
        exact key M [(2, 6), (0, 1), (9, 8)] [0, 1, 3] [2, 4, 5, 6, 7, 8, 9] [1, 3, 7, 0, 9, 2, 2, 4, 4, 8] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
    · -- x0 = 2
      obtain ⟨x9, hx9, hx9a, hx9b⟩ := extra (M.getD 9 []) 0 1 (hN 9 (by norm_num) 0 (by decide)) (hN 9 (by norm_num) 1 (by decide)) (h 9 (by norm_num)).2.2
      have hx9c := (h 9 (by norm_num)).2.1 x9 hx9
      have hx9d : x9 = 2 ∨ x9 = 3 ∨ x9 = 4 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 := by omega
      rcases hx9d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- x9 = 2
        exact key M [(2, 6), (0, 2), (9, 2)] [0, 1, 3, 5] [2, 4, 6, 7, 8, 9] [5, 3, 7, 0, 9, 1, 2, 4, 4, 2] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 3
        exact key M [(2, 6), (0, 2), (9, 3)] [1, 2, 6] [3, 4, 7, 8, 9] [0, 2, 6, 4, 9, 0, 1, 3, 3, 3] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 4
        exact key M [(2, 6), (0, 2), (9, 4)] [0, 1, 3, 5] [2, 4, 6, 7, 8, 9] [5, 3, 7, 0, 9, 1, 2, 4, 4, 4] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 5
        exact key M [(2, 6), (0, 2), (9, 5)] [0, 1, 3, 6] [2, 4, 5, 7, 8, 9] [6, 3, 7, 0, 9, 2, 1, 4, 4, 5] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 6
        exact key M [(2, 6), (0, 2), (9, 6)] [0, 1, 3, 5] [2, 4, 6, 7, 8, 9] [5, 3, 7, 0, 9, 1, 2, 4, 4, 6] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 7
        exact key M [(2, 6), (0, 2), (9, 7)] [0, 1, 3, 5] [2, 4, 6, 7, 8, 9] [5, 3, 7, 0, 9, 1, 2, 4, 4, 7] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x9 = 8
        exact key M [(2, 6), (0, 2), (9, 8)] [0, 1, 3, 5] [2, 4, 6, 7, 8, 9] [5, 3, 7, 0, 9, 1, 2, 4, 4, 8] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
    · -- x0 = 3
      exact key M [(2, 6), (0, 3)] [1, 2, 6] [0, 3, 4, 7, 8, 9] [3, 2, 6, 0, 0, 0, 1, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x0 = 4
      exact key M [(2, 6), (0, 4)] [1, 2, 6] [0, 3, 4, 7, 8, 9] [4, 2, 6, 0, 0, 0, 1, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x0 = 7
      exact key M [(2, 6), (0, 7)] [1, 2, 6] [0, 3, 4, 7, 8, 9] [7, 2, 6, 0, 0, 0, 1, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x0 = 8
      exact key M [(2, 6), (0, 8)] [1, 2, 6] [0, 3, 4, 7, 8, 9] [8, 2, 6, 0, 0, 0, 1, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x0 = 9
      exact key M [(2, 6), (0, 9)] [1, 2, 6] [0, 3, 4, 7, 8, 9] [9, 2, 6, 0, 0, 0, 1, 3, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
  · -- x2 = 9
    obtain ⟨x3, hx3, hx3a, hx3b⟩ := extra (M.getD 3 []) 0 4 (hN 3 (by norm_num) 0 (by decide)) (hN 3 (by norm_num) 4 (by decide)) (h 3 (by norm_num)).2.2
    have hx3c := (h 3 (by norm_num)).2.1 x3 hx3
    have hx3d : x3 = 1 ∨ x3 = 2 ∨ x3 = 5 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 9 := by omega
    rcases hx3d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- x3 = 1
      exact key M [(2, 9), (3, 1)] [1, 3] [0, 2, 4, 5, 6, 7, 8, 9] [5, 3, 7, 1, 0, 2, 2, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x3 = 2
      obtain ⟨x6, hx6, hx6a, hx6b⟩ := extra (M.getD 6 []) 1 2 (hN 6 (by norm_num) 1 (by decide)) (hN 6 (by norm_num) 2 (by decide)) (h 6 (by norm_num)).2.2
      have hx6c := (h 6 (by norm_num)).2.1 x6 hx6
      have hx6d : x6 = 0 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 := by omega
      rcases hx6d with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- x6 = 0
        exact key M [(2, 9), (3, 2), (6, 0)] [1, 2, 3, 7] [0, 4, 5, 6, 8, 9] [5, 2, 7, 2, 0, 6, 0, 3, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 3
        exact key M [(2, 9), (3, 2), (6, 3)] [1, 2, 9] [0, 3, 4, 5, 6, 7, 8] [5, 2, 9, 0, 0, 6, 3, 3, 3, 1] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 4
        exact key M [(2, 9), (3, 2), (6, 4)] [1, 2, 3, 7] [0, 4, 5, 6, 8, 9] [5, 2, 7, 2, 0, 6, 4, 3, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 5
        exact key M [(2, 9), (3, 2), (6, 5)] [1, 2, 3, 7] [0, 4, 5, 6, 8, 9] [5, 2, 7, 2, 0, 6, 5, 3, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 7
        exact key M [(2, 9), (3, 2), (6, 7)] [1, 2, 9] [0, 3, 4, 5, 6, 7, 8] [5, 2, 9, 0, 0, 6, 7, 3, 3, 1] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 8
        exact key M [(2, 9), (3, 2), (6, 8)] [1, 2, 3, 7] [0, 4, 5, 6, 8, 9] [5, 2, 7, 2, 0, 6, 8, 3, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
      · -- x6 = 9
        exact key M [(2, 9), (3, 2), (6, 9)] [1, 2, 3, 7] [0, 4, 5, 6, 8, 9] [5, 2, 7, 2, 0, 6, 9, 3, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl | rfl <;> assumption)
    · -- x3 = 5
      exact key M [(2, 9), (3, 5)] [1, 3, 5] [0, 2, 4, 6, 7, 8, 9] [6, 3, 7, 5, 0, 1, 2, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x3 = 6
      exact key M [(2, 9), (3, 6)] [1, 3, 6] [0, 2, 4, 5, 7, 8, 9] [5, 3, 7, 6, 0, 2, 1, 4, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x3 = 7
      exact key M [(2, 9), (3, 7)] [1, 3, 7] [0, 2, 4, 5, 6, 8, 9] [5, 3, 8, 7, 0, 2, 2, 3, 4, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x3 = 8
      exact key M [(2, 9), (3, 8)] [0, 1, 2, 4, 5, 7] [3, 8] [5, 2, 7, 8, 0, 1, 0, 4, 3, 0] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
    · -- x3 = 9
      exact key M [(2, 9), (3, 9)] [1, 3, 9] [0, 2, 4, 5, 6, 7, 8] [5, 3, 7, 9, 0, 2, 2, 4, 4, 1] (by decide) hN (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; rcases he with rfl | rfl <;> assumption)
