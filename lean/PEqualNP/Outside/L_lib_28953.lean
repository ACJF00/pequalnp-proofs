import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28953_aux

def NL : List (List ℕ) := [[2, 3], [5, 6], [3, 7], [4, 8], [1, 9], [0, 2, 6], [0, 2], [3, 4], [1, 4], [0, 1]]

theorem iter_mem (f : List ℕ) (S : List ℕ) (hS : ∀ x ∈ S, f.getD x 0 ∈ S) (a : ℕ) (ha : a ∈ S) :
    ∀ i, (fun x => f.getD x 0)^[i] a ∈ S := by
  intro i
  induction i with
  | zero => simpa using ha
  | succ n ih => rw [Function.iterate_succ_apply']; exact hS _ ih

theorem leaf (M : List (List ℕ)) (f S T : List ℕ) (h1 : 1 ∈ S) (h2 : 2 ∈ T)
    (hS : ∀ x ∈ S, f.getD x 0 ∈ S) (hT : ∀ x ∈ T, f.getD x 0 ∈ T) (hd : ∀ x ∈ S, x ∉ T)
    (hM : ∀ x ∈ S ++ T, f.getD x 0 ∈ M.getD x []) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  refine ⟨fun i => (fun x => f.getD x 0)^[i] 1, fun i => (fun x => f.getD x 0)^[i] 2, rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    exact ⟨hM _ (List.mem_append_left _ (iter_mem f S hS 1 h1 i)),
      hM _ (List.mem_append_right _ (iter_mem f T hT 2 h2 i))⟩
  · intro i j h
    have hj := iter_mem f T hT 2 h2 j
    simp only at h
    rw [← h] at hj
    exact hd _ (iter_mem f S hS 1 h1 i) hj

theorem extra (L l : List ℕ) (hL : 3 ≤ L.toFinset.card) (hl : l.length ≤ 2) : ∃ w ∈ L, w ∉ l := by
  by_contra h
  push_neg at h
  have hsub : L.toFinset ⊆ l.toFinset := by
    intro x hx
    simp only [List.mem_toFinset] at hx ⊢
    exact h x hx
  have h3 := Finset.card_le_card hsub
  have h4 := List.toFinset_card_le l
  omega

theorem main (M : List (List ℕ)) (hlen : M.length = 10)
    (hM : ∀ v : ℕ, v < 10 → (∀ w ∈ NL.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have nN : ∀ v w, v < 10 → w ∈ NL.getD v [] → w ∈ M.getD v [] := fun v w hv h => (hM v hv).1 w h
  have ex : ∀ v, v < 10 → (NL.getD v []).length ≤ 2 →
      ∃ w, w ∈ M.getD v [] ∧ w < 10 ∧ w ≠ v ∧ w ∉ NL.getD v [] := by
    intro v hv hl
    obtain ⟨w, hw, hwn⟩ := extra _ _ (hM v hv).2.2 hl
    exact ⟨w, hw, ((hM v hv).2.1 w hw).1, ((hM v hv).2.1 w hw).2, hwn⟩
  obtain ⟨w, e9, hwlt, hwne, hwN⟩ := ex 9 (by norm_num) (by decide)
  interval_cases w
  · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
  · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
  · -- 9->2
    exact leaf M [3, 5, 7, 8, 9, 0, 2, 4, 1, 2] [0, 1, 3, 5, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro x hx
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact nN 0 3 (by norm_num) (by decide)
      · exact nN 1 5 (by norm_num) (by decide)
      · exact nN 3 8 (by norm_num) (by decide)
      · exact nN 5 0 (by norm_num) (by decide)
      · exact nN 8 1 (by norm_num) (by decide)
      · exact nN 2 7 (by norm_num) (by decide)
      · exact nN 4 9 (by norm_num) (by decide)
      · exact nN 6 2 (by norm_num) (by decide)
      · exact nN 7 4 (by norm_num) (by decide)
      · exact e9
      )
  · -- 9->3
    obtain ⟨w, e0, hwlt, hwne, hwN⟩ := ex 0 (by norm_num) (by decide)
    interval_cases w
    · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
    · -- 0->1
      exact leaf M [1, 5, 3, 4, 9, 0, 2, 3, 4, 3] [0, 1, 5] [2, 3, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
        intro x hx
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact e0
        · exact nN 1 5 (by norm_num) (by decide)
        · exact nN 5 0 (by norm_num) (by decide)
        · exact nN 2 3 (by norm_num) (by decide)
        · exact nN 3 4 (by norm_num) (by decide)
        · exact nN 4 9 (by norm_num) (by decide)
        · exact nN 6 2 (by norm_num) (by decide)
        · exact nN 7 3 (by norm_num) (by decide)
        · exact nN 8 4 (by norm_num) (by decide)
        · exact e9
        )
    · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
    · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
    · -- 0->4
      obtain ⟨w, e8, hwlt, hwne, hwN⟩ := ex 8 (by norm_num) (by decide)
      interval_cases w
      · -- 8->0
        obtain ⟨w, e6, hwlt, hwne, hwN⟩ := ex 6 (by norm_num) (by decide)
        interval_cases w
        · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
        · -- 6->1
          exact leaf M [2, 6, 3, 4, 9, 0, 1, 3, 0, 0] [1, 6] [0, 2, 3, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact nN 4 9 (by norm_num) (by decide)
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact e8
            · exact nN 9 0 (by norm_num) (by decide)
            )
        · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
        · -- 6->3
          exact leaf M [2, 6, 7, 8, 9, 0, 3, 4, 1, 0] [1, 3, 6, 8] [0, 2, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact nN 3 8 (by norm_num) (by decide)
            · exact e6
            · exact nN 8 1 (by norm_num) (by decide)
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 7 (by norm_num) (by decide)
            · exact nN 4 9 (by norm_num) (by decide)
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 4 (by norm_num) (by decide)
            · exact nN 9 0 (by norm_num) (by decide)
            )
        · -- 6->4
          exact leaf M [2, 6, 3, 8, 1, 0, 4, 3, 0, 0] [1, 4, 6] [0, 2, 3, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact nN 4 1 (by norm_num) (by decide)
            · exact e6
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 8 (by norm_num) (by decide)
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact e8
            · exact nN 9 0 (by norm_num) (by decide)
            )
        · -- 6->5
          exact leaf M [2, 5, 3, 4, 9, 6, 5, 3, 0, 0] [1, 5, 6] [0, 2, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 5 (by norm_num) (by decide)
            · exact nN 5 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact nN 4 9 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact e8
            · exact nN 9 0 (by norm_num) (by decide)
            )
        · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
        · -- 6->7
          exact leaf M [2, 6, 3, 8, 1, 0, 7, 4, 0, 0] [1, 4, 6, 7] [0, 2, 3, 5, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact nN 4 1 (by norm_num) (by decide)
            · exact e6
            · exact nN 7 4 (by norm_num) (by decide)
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 8 (by norm_num) (by decide)
            · exact nN 5 0 (by norm_num) (by decide)
            · exact e8
            · exact nN 9 0 (by norm_num) (by decide)
            )
        · -- 6->8
          exact leaf M [2, 6, 3, 4, 9, 0, 8, 3, 1, 0] [1, 6, 8] [0, 2, 3, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 8 1 (by norm_num) (by decide)
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact nN 4 9 (by norm_num) (by decide)
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact nN 9 0 (by norm_num) (by decide)
            )
        · -- 6->9
          exact leaf M [2, 6, 3, 8, 0, 0, 9, 3, 0, 1] [1, 6, 9] [0, 2, 3, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 9 1 (by norm_num) (by decide)
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 8 (by norm_num) (by decide)
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact e8
            )
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · -- 8->2
        exact leaf M [4, 5, 3, 8, 1, 0, 2, 3, 2, 3] [0, 1, 4, 5] [2, 3, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 4 1 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 8 (by norm_num) (by decide)
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact e8
          · exact e9
          )
      · -- 8->3
        exact leaf M [4, 5, 3, 8, 1, 0, 2, 3, 3, 3] [0, 1, 4, 5] [2, 3, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 4 1 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 8 (by norm_num) (by decide)
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact e8
          · exact e9
          )
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · -- 8->5
        exact leaf M [4, 6, 3, 8, 1, 2, 0, 3, 5, 3] [0, 1, 4, 6] [2, 3, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 6 (by norm_num) (by decide)
          · exact nN 4 1 (by norm_num) (by decide)
          · exact nN 6 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 8 (by norm_num) (by decide)
          · exact nN 5 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact e8
          · exact e9
          )
      · -- 8->6
        exact leaf M [4, 5, 3, 8, 1, 0, 2, 3, 6, 3] [0, 1, 4, 5] [2, 3, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 4 1 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 8 (by norm_num) (by decide)
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact e8
          · exact e9
          )
      · -- 8->7
        exact leaf M [4, 5, 3, 8, 1, 0, 2, 3, 7, 3] [0, 1, 4, 5] [2, 3, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 4 1 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 8 (by norm_num) (by decide)
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact e8
          · exact e9
          )
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · -- 8->9
        exact leaf M [4, 5, 3, 8, 1, 0, 2, 3, 9, 3] [0, 1, 4, 5] [2, 3, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 4 1 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 8 (by norm_num) (by decide)
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact e8
          · exact e9
          )
    · -- 0->5
      exact leaf M [5, 5, 3, 4, 9, 0, 2, 3, 4, 3] [0, 1, 5] [2, 3, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
        intro x hx
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact e0
        · exact nN 1 5 (by norm_num) (by decide)
        · exact nN 5 0 (by norm_num) (by decide)
        · exact nN 2 3 (by norm_num) (by decide)
        · exact nN 3 4 (by norm_num) (by decide)
        · exact nN 4 9 (by norm_num) (by decide)
        · exact nN 6 2 (by norm_num) (by decide)
        · exact nN 7 3 (by norm_num) (by decide)
        · exact nN 8 4 (by norm_num) (by decide)
        · exact e9
        )
    · -- 0->6
      exact leaf M [6, 6, 3, 4, 9, 2, 0, 3, 4, 3] [0, 1, 6] [2, 3, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
        intro x hx
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact e0
        · exact nN 1 6 (by norm_num) (by decide)
        · exact nN 6 0 (by norm_num) (by decide)
        · exact nN 2 3 (by norm_num) (by decide)
        · exact nN 3 4 (by norm_num) (by decide)
        · exact nN 4 9 (by norm_num) (by decide)
        · exact nN 5 2 (by norm_num) (by decide)
        · exact nN 7 3 (by norm_num) (by decide)
        · exact nN 8 4 (by norm_num) (by decide)
        · exact e9
        )
    · -- 0->7
      obtain ⟨w, e7, hwlt, hwne, hwN⟩ := ex 7 (by norm_num) (by decide)
      interval_cases w
      · -- 7->0
        exact leaf M [7, 5, 3, 4, 9, 0, 2, 0, 4, 3] [0, 1, 5, 7] [2, 3, 4, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact e7
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact nN 4 9 (by norm_num) (by decide)
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          · exact e9
          )
      · -- 7->1
        exact leaf M [7, 5, 3, 4, 9, 0, 2, 1, 4, 3] [0, 1, 5, 7] [2, 3, 4, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact e7
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact nN 4 9 (by norm_num) (by decide)
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          · exact e9
          )
      · -- 7->2
        exact leaf M [3, 5, 7, 4, 1, 0, 2, 2, 0, 0] [0, 1, 3, 4, 5] [2, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact nN 0 3 (by norm_num) (by decide)
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact nN 4 1 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 2 7 (by norm_num) (by decide)
          · exact nN 6 2 (by norm_num) (by decide)
          · exact e7
          )
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · -- 7->5
        exact leaf M [7, 5, 3, 4, 9, 0, 2, 5, 4, 3] [0, 1, 5, 7] [2, 3, 4, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact e7
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact nN 4 9 (by norm_num) (by decide)
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          · exact e9
          )
      · -- 7->6
        exact leaf M [7, 6, 3, 4, 9, 2, 0, 6, 4, 3] [0, 1, 6, 7] [2, 3, 4, 5, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 6 (by norm_num) (by decide)
          · exact nN 6 0 (by norm_num) (by decide)
          · exact e7
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact nN 4 9 (by norm_num) (by decide)
          · exact nN 5 2 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          · exact e9
          )
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · -- 7->8
        exact leaf M [7, 5, 3, 4, 9, 0, 2, 8, 1, 3] [0, 1, 5, 7, 8] [2, 3, 4, 6, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact e7
          · exact nN 8 1 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact nN 4 9 (by norm_num) (by decide)
          · exact nN 6 2 (by norm_num) (by decide)
          · exact e9
          )
      · -- 7->9
        obtain ⟨w, e4, hwlt, hwne, hwN⟩ := ex 4 (by norm_num) (by decide)
        interval_cases w
        · -- 4->0
          obtain ⟨w, e6, hwlt, hwne, hwN⟩ := ex 6 (by norm_num) (by decide)
          interval_cases w
          · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
          · -- 6->1
            exact leaf M [2, 6, 3, 4, 0, 0, 1, 3, 4, 0] [1, 6] [0, 2, 3, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact e6
              · exact nN 0 2 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 4 (by norm_num) (by decide)
              · exact e4
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 7 3 (by norm_num) (by decide)
              · exact nN 8 4 (by norm_num) (by decide)
              · exact nN 9 0 (by norm_num) (by decide)
              )
          · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
          · -- 6->3
            exact leaf M [2, 6, 7, 4, 1, 0, 3, 9, 0, 0] [1, 3, 4, 6] [0, 2, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact nN 3 4 (by norm_num) (by decide)
              · exact nN 4 1 (by norm_num) (by decide)
              · exact e6
              · exact nN 0 2 (by norm_num) (by decide)
              · exact nN 2 7 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact e7
              · exact nN 9 0 (by norm_num) (by decide)
              )
          · -- 6->4
            exact leaf M [2, 6, 7, 0, 1, 0, 4, 9, 0, 0] [1, 4, 6] [0, 2, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact nN 4 1 (by norm_num) (by decide)
              · exact e6
              · exact nN 0 2 (by norm_num) (by decide)
              · exact nN 2 7 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact e7
              · exact nN 9 0 (by norm_num) (by decide)
              )
          · -- 6->5
            exact leaf M [2, 5, 3, 4, 0, 6, 5, 3, 4, 0] [1, 5, 6] [0, 2, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 5 (by norm_num) (by decide)
              · exact nN 5 6 (by norm_num) (by decide)
              · exact e6
              · exact nN 0 2 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 4 (by norm_num) (by decide)
              · exact e4
              · exact nN 7 3 (by norm_num) (by decide)
              · exact nN 8 4 (by norm_num) (by decide)
              · exact nN 9 0 (by norm_num) (by decide)
              )
          · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
          · -- 6->7
            exact leaf M [2, 6, 3, 4, 0, 0, 7, 9, 4, 1] [1, 6, 7, 9] [0, 2, 3, 4, 5, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact e6
              · exact e7
              · exact nN 9 1 (by norm_num) (by decide)
              · exact nN 0 2 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 4 (by norm_num) (by decide)
              · exact e4
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 8 4 (by norm_num) (by decide)
              )
          · -- 6->8
            exact leaf M [2, 6, 3, 4, 0, 0, 8, 3, 1, 0] [1, 6, 8] [0, 2, 3, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact e6
              · exact nN 8 1 (by norm_num) (by decide)
              · exact nN 0 2 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 4 (by norm_num) (by decide)
              · exact e4
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 7 3 (by norm_num) (by decide)
              · exact nN 9 0 (by norm_num) (by decide)
              )
          · -- 6->9
            exact leaf M [2, 6, 3, 4, 0, 0, 9, 3, 4, 1] [1, 6, 9] [0, 2, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact e6
              · exact nN 9 1 (by norm_num) (by decide)
              · exact nN 0 2 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 4 (by norm_num) (by decide)
              · exact e4
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 7 3 (by norm_num) (by decide)
              · exact nN 8 4 (by norm_num) (by decide)
              )
        · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
        · -- 4->2
          exact leaf M [3, 5, 7, 8, 2, 0, 2, 4, 1, 0] [0, 1, 3, 5, 8] [2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 0 3 (by norm_num) (by decide)
            · exact nN 1 5 (by norm_num) (by decide)
            · exact nN 3 8 (by norm_num) (by decide)
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 8 1 (by norm_num) (by decide)
            · exact nN 2 7 (by norm_num) (by decide)
            · exact e4
            · exact nN 6 2 (by norm_num) (by decide)
            · exact nN 7 4 (by norm_num) (by decide)
            )
        · -- 4->3
          exact leaf M [7, 5, 3, 4, 3, 0, 2, 9, 4, 0] [0, 1, 5, 7, 9] [2, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact e0
            · exact nN 1 5 (by norm_num) (by decide)
            · exact nN 5 0 (by norm_num) (by decide)
            · exact e7
            · exact nN 9 0 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact e4
            · exact nN 6 2 (by norm_num) (by decide)
            · exact nN 8 4 (by norm_num) (by decide)
            )
        · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
        · -- 4->5
          exact leaf M [3, 6, 7, 8, 5, 2, 0, 4, 1, 0] [0, 1, 3, 6, 8] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 0 3 (by norm_num) (by decide)
            · exact nN 1 6 (by norm_num) (by decide)
            · exact nN 3 8 (by norm_num) (by decide)
            · exact nN 6 0 (by norm_num) (by decide)
            · exact nN 8 1 (by norm_num) (by decide)
            · exact nN 2 7 (by norm_num) (by decide)
            · exact e4
            · exact nN 5 2 (by norm_num) (by decide)
            · exact nN 7 4 (by norm_num) (by decide)
            )
        · -- 4->6
          exact leaf M [3, 5, 7, 8, 6, 0, 2, 4, 1, 0] [0, 1, 3, 5, 8] [2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 0 3 (by norm_num) (by decide)
            · exact nN 1 5 (by norm_num) (by decide)
            · exact nN 3 8 (by norm_num) (by decide)
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 8 1 (by norm_num) (by decide)
            · exact nN 2 7 (by norm_num) (by decide)
            · exact e4
            · exact nN 6 2 (by norm_num) (by decide)
            · exact nN 7 4 (by norm_num) (by decide)
            )
        · -- 4->7
          exact leaf M [3, 5, 7, 8, 7, 0, 2, 4, 1, 0] [0, 1, 3, 5, 8] [2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 0 3 (by norm_num) (by decide)
            · exact nN 1 5 (by norm_num) (by decide)
            · exact nN 3 8 (by norm_num) (by decide)
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 8 1 (by norm_num) (by decide)
            · exact nN 2 7 (by norm_num) (by decide)
            · exact e4
            · exact nN 6 2 (by norm_num) (by decide)
            · exact nN 7 4 (by norm_num) (by decide)
            )
        · -- 4->8
          exact leaf M [7, 5, 3, 4, 8, 0, 2, 9, 4, 0] [0, 1, 5, 7, 9] [2, 3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact e0
            · exact nN 1 5 (by norm_num) (by decide)
            · exact nN 5 0 (by norm_num) (by decide)
            · exact e7
            · exact nN 9 0 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact e4
            · exact nN 6 2 (by norm_num) (by decide)
            · exact nN 8 4 (by norm_num) (by decide)
            )
        · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
    · -- 0->8
      exact leaf M [8, 5, 3, 4, 9, 0, 2, 3, 1, 3] [0, 1, 5, 8] [2, 3, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
        intro x hx
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact e0
        · exact nN 1 5 (by norm_num) (by decide)
        · exact nN 5 0 (by norm_num) (by decide)
        · exact nN 8 1 (by norm_num) (by decide)
        · exact nN 2 3 (by norm_num) (by decide)
        · exact nN 3 4 (by norm_num) (by decide)
        · exact nN 4 9 (by norm_num) (by decide)
        · exact nN 6 2 (by norm_num) (by decide)
        · exact nN 7 3 (by norm_num) (by decide)
        · exact e9
        )
    · -- 0->9
      obtain ⟨w, e4, hwlt, hwne, hwN⟩ := ex 4 (by norm_num) (by decide)
      interval_cases w
      · -- 4->0
        obtain ⟨w, e6, hwlt, hwne, hwN⟩ := ex 6 (by norm_num) (by decide)
        interval_cases w
        · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
        · -- 6->1
          exact leaf M [2, 6, 3, 4, 0, 0, 1, 3, 4, 0] [1, 6] [0, 2, 3, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact e4
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact nN 8 4 (by norm_num) (by decide)
            · exact nN 9 0 (by norm_num) (by decide)
            )
        · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
        · -- 6->3
          exact leaf M [2, 6, 7, 8, 0, 0, 3, 4, 1, 0] [1, 3, 6, 8] [0, 2, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact nN 3 8 (by norm_num) (by decide)
            · exact e6
            · exact nN 8 1 (by norm_num) (by decide)
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 7 (by norm_num) (by decide)
            · exact e4
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 4 (by norm_num) (by decide)
            · exact nN 9 0 (by norm_num) (by decide)
            )
        · -- 6->4
          obtain ⟨w, e8, hwlt, hwne, hwN⟩ := ex 8 (by norm_num) (by decide)
          interval_cases w
          · -- 8->0
            exact leaf M [2, 6, 3, 8, 1, 0, 4, 3, 0, 0] [1, 4, 6] [0, 2, 3, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact nN 4 1 (by norm_num) (by decide)
              · exact e6
              · exact nN 0 2 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 8 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 7 3 (by norm_num) (by decide)
              · exact e8
              · exact nN 9 0 (by norm_num) (by decide)
              )
          · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
          · -- 8->2
            exact leaf M [2, 6, 3, 8, 1, 0, 4, 3, 2, 0] [1, 4, 6] [0, 2, 3, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact nN 4 1 (by norm_num) (by decide)
              · exact e6
              · exact nN 0 2 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 8 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 7 3 (by norm_num) (by decide)
              · exact e8
              · exact nN 9 0 (by norm_num) (by decide)
              )
          · -- 8->3
            exact leaf M [2, 6, 3, 8, 1, 0, 4, 3, 3, 0] [1, 4, 6] [0, 2, 3, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact nN 4 1 (by norm_num) (by decide)
              · exact e6
              · exact nN 0 2 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 8 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 7 3 (by norm_num) (by decide)
              · exact e8
              · exact nN 9 0 (by norm_num) (by decide)
              )
          · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
          · -- 8->5
            exact leaf M [2, 6, 3, 8, 1, 0, 4, 3, 5, 0] [1, 4, 6] [0, 2, 3, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact nN 4 1 (by norm_num) (by decide)
              · exact e6
              · exact nN 0 2 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 8 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 7 3 (by norm_num) (by decide)
              · exact e8
              · exact nN 9 0 (by norm_num) (by decide)
              )
          · -- 8->6
            exact leaf M [9, 5, 3, 8, 0, 0, 2, 3, 6, 0] [0, 1, 5, 9] [2, 3, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact e0
              · exact nN 1 5 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 9 0 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 8 (by norm_num) (by decide)
              · exact nN 6 2 (by norm_num) (by decide)
              · exact nN 7 3 (by norm_num) (by decide)
              · exact e8
              )
          · -- 8->7
            exact leaf M [2, 6, 3, 8, 1, 0, 4, 3, 7, 0] [1, 4, 6] [0, 2, 3, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact nN 4 1 (by norm_num) (by decide)
              · exact e6
              · exact nN 0 2 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 8 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 7 3 (by norm_num) (by decide)
              · exact e8
              · exact nN 9 0 (by norm_num) (by decide)
              )
          · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
          · -- 8->9
            exact leaf M [2, 6, 3, 8, 1, 0, 4, 3, 9, 0] [1, 4, 6] [0, 2, 3, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact nN 4 1 (by norm_num) (by decide)
              · exact e6
              · exact nN 0 2 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 8 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 7 3 (by norm_num) (by decide)
              · exact e8
              · exact nN 9 0 (by norm_num) (by decide)
              )
        · -- 6->5
          exact leaf M [2, 5, 3, 4, 0, 6, 5, 3, 4, 0] [1, 5, 6] [0, 2, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 5 (by norm_num) (by decide)
            · exact nN 5 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact e4
            · exact nN 7 3 (by norm_num) (by decide)
            · exact nN 8 4 (by norm_num) (by decide)
            · exact nN 9 0 (by norm_num) (by decide)
            )
        · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
        · -- 6->7
          obtain ⟨w, e8, hwlt, hwne, hwN⟩ := ex 8 (by norm_num) (by decide)
          interval_cases w
          · -- 8->0
            exact leaf M [2, 6, 3, 8, 1, 0, 7, 4, 0, 0] [1, 4, 6, 7] [0, 2, 3, 5, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact nN 4 1 (by norm_num) (by decide)
              · exact e6
              · exact nN 7 4 (by norm_num) (by decide)
              · exact nN 0 2 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 8 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact e8
              · exact nN 9 0 (by norm_num) (by decide)
              )
          · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
          · -- 8->2
            exact leaf M [9, 5, 3, 8, 0, 0, 2, 3, 2, 0] [0, 1, 5, 9] [2, 3, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact e0
              · exact nN 1 5 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 9 0 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 8 (by norm_num) (by decide)
              · exact nN 6 2 (by norm_num) (by decide)
              · exact nN 7 3 (by norm_num) (by decide)
              · exact e8
              )
          · -- 8->3
            exact leaf M [9, 5, 3, 8, 0, 0, 2, 3, 3, 0] [0, 1, 5, 9] [2, 3, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact e0
              · exact nN 1 5 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 9 0 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 8 (by norm_num) (by decide)
              · exact nN 6 2 (by norm_num) (by decide)
              · exact nN 7 3 (by norm_num) (by decide)
              · exact e8
              )
          · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
          · -- 8->5
            exact leaf M [9, 6, 3, 8, 0, 2, 0, 3, 5, 0] [0, 1, 6, 9] [2, 3, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact e0
              · exact nN 1 6 (by norm_num) (by decide)
              · exact nN 6 0 (by norm_num) (by decide)
              · exact nN 9 0 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 8 (by norm_num) (by decide)
              · exact nN 5 2 (by norm_num) (by decide)
              · exact nN 7 3 (by norm_num) (by decide)
              · exact e8
              )
          · -- 8->6
            exact leaf M [9, 5, 3, 8, 0, 0, 2, 3, 6, 0] [0, 1, 5, 9] [2, 3, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact e0
              · exact nN 1 5 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 9 0 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 8 (by norm_num) (by decide)
              · exact nN 6 2 (by norm_num) (by decide)
              · exact nN 7 3 (by norm_num) (by decide)
              · exact e8
              )
          · -- 8->7
            exact leaf M [9, 5, 3, 8, 0, 0, 2, 3, 7, 0] [0, 1, 5, 9] [2, 3, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact e0
              · exact nN 1 5 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 9 0 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 8 (by norm_num) (by decide)
              · exact nN 6 2 (by norm_num) (by decide)
              · exact nN 7 3 (by norm_num) (by decide)
              · exact e8
              )
          · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
          · -- 8->9
            exact leaf M [2, 6, 3, 8, 1, 0, 7, 4, 9, 0] [1, 4, 6, 7] [0, 2, 3, 5, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact nN 4 1 (by norm_num) (by decide)
              · exact e6
              · exact nN 7 4 (by norm_num) (by decide)
              · exact nN 0 2 (by norm_num) (by decide)
              · exact nN 2 3 (by norm_num) (by decide)
              · exact nN 3 8 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact e8
              · exact nN 9 0 (by norm_num) (by decide)
              )
        · -- 6->8
          exact leaf M [2, 6, 3, 4, 0, 0, 8, 3, 1, 0] [1, 6, 8] [0, 2, 3, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 8 1 (by norm_num) (by decide)
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact e4
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact nN 9 0 (by norm_num) (by decide)
            )
        · -- 6->9
          exact leaf M [2, 6, 3, 4, 0, 0, 9, 3, 4, 1] [1, 6, 9] [0, 2, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 9 1 (by norm_num) (by decide)
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact e4
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact nN 8 4 (by norm_num) (by decide)
            )
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · -- 4->2
        exact leaf M [9, 5, 3, 4, 2, 0, 2, 3, 4, 0] [0, 1, 5, 9] [2, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 9 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact e4
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          )
      · -- 4->3
        exact leaf M [9, 5, 3, 4, 3, 0, 2, 3, 4, 0] [0, 1, 5, 9] [2, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 9 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact e4
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          )
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · -- 4->5
        exact leaf M [9, 6, 3, 4, 5, 2, 0, 3, 4, 0] [0, 1, 6, 9] [2, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 6 (by norm_num) (by decide)
          · exact nN 6 0 (by norm_num) (by decide)
          · exact nN 9 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact e4
          · exact nN 5 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          )
      · -- 4->6
        exact leaf M [9, 5, 3, 4, 6, 0, 2, 3, 4, 0] [0, 1, 5, 9] [2, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 9 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact e4
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          )
      · -- 4->7
        exact leaf M [9, 5, 3, 4, 7, 0, 2, 3, 4, 0] [0, 1, 5, 9] [2, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 9 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact e4
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          )
      · -- 4->8
        exact leaf M [9, 5, 3, 4, 8, 0, 2, 3, 4, 0] [0, 1, 5, 9] [2, 3, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 9 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact e4
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          )
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
  · -- 9->4
    exact leaf M [3, 5, 7, 8, 9, 0, 2, 4, 1, 4] [0, 1, 3, 5, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro x hx
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact nN 0 3 (by norm_num) (by decide)
      · exact nN 1 5 (by norm_num) (by decide)
      · exact nN 3 8 (by norm_num) (by decide)
      · exact nN 5 0 (by norm_num) (by decide)
      · exact nN 8 1 (by norm_num) (by decide)
      · exact nN 2 7 (by norm_num) (by decide)
      · exact nN 4 9 (by norm_num) (by decide)
      · exact nN 6 2 (by norm_num) (by decide)
      · exact nN 7 4 (by norm_num) (by decide)
      · exact e9
      )
  · -- 9->5
    exact leaf M [3, 6, 7, 8, 9, 2, 0, 4, 1, 5] [0, 1, 3, 6, 8] [2, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro x hx
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact nN 0 3 (by norm_num) (by decide)
      · exact nN 1 6 (by norm_num) (by decide)
      · exact nN 3 8 (by norm_num) (by decide)
      · exact nN 6 0 (by norm_num) (by decide)
      · exact nN 8 1 (by norm_num) (by decide)
      · exact nN 2 7 (by norm_num) (by decide)
      · exact nN 4 9 (by norm_num) (by decide)
      · exact nN 5 2 (by norm_num) (by decide)
      · exact nN 7 4 (by norm_num) (by decide)
      · exact e9
      )
  · -- 9->6
    exact leaf M [3, 5, 7, 8, 9, 0, 2, 4, 1, 6] [0, 1, 3, 5, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro x hx
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact nN 0 3 (by norm_num) (by decide)
      · exact nN 1 5 (by norm_num) (by decide)
      · exact nN 3 8 (by norm_num) (by decide)
      · exact nN 5 0 (by norm_num) (by decide)
      · exact nN 8 1 (by norm_num) (by decide)
      · exact nN 2 7 (by norm_num) (by decide)
      · exact nN 4 9 (by norm_num) (by decide)
      · exact nN 6 2 (by norm_num) (by decide)
      · exact nN 7 4 (by norm_num) (by decide)
      · exact e9
      )
  · -- 9->7
    exact leaf M [3, 5, 7, 8, 9, 0, 2, 4, 1, 7] [0, 1, 3, 5, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
      intro x hx
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact nN 0 3 (by norm_num) (by decide)
      · exact nN 1 5 (by norm_num) (by decide)
      · exact nN 3 8 (by norm_num) (by decide)
      · exact nN 5 0 (by norm_num) (by decide)
      · exact nN 8 1 (by norm_num) (by decide)
      · exact nN 2 7 (by norm_num) (by decide)
      · exact nN 4 9 (by norm_num) (by decide)
      · exact nN 6 2 (by norm_num) (by decide)
      · exact nN 7 4 (by norm_num) (by decide)
      · exact e9
      )
  · -- 9->8
    obtain ⟨w, e3, hwlt, hwne, hwN⟩ := ex 3 (by norm_num) (by decide)
    interval_cases w
    · -- 3->0
      exact leaf M [3, 5, 7, 0, 9, 0, 2, 4, 4, 8] [0, 1, 3, 5] [2, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
        intro x hx
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact nN 0 3 (by norm_num) (by decide)
        · exact nN 1 5 (by norm_num) (by decide)
        · exact e3
        · exact nN 5 0 (by norm_num) (by decide)
        · exact nN 2 7 (by norm_num) (by decide)
        · exact nN 4 9 (by norm_num) (by decide)
        · exact nN 6 2 (by norm_num) (by decide)
        · exact nN 7 4 (by norm_num) (by decide)
        · exact nN 8 4 (by norm_num) (by decide)
        · exact e9
        )
    · -- 3->1
      exact leaf M [3, 5, 7, 1, 9, 0, 2, 4, 4, 8] [0, 1, 3, 5] [2, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
        intro x hx
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact nN 0 3 (by norm_num) (by decide)
        · exact nN 1 5 (by norm_num) (by decide)
        · exact e3
        · exact nN 5 0 (by norm_num) (by decide)
        · exact nN 2 7 (by norm_num) (by decide)
        · exact nN 4 9 (by norm_num) (by decide)
        · exact nN 6 2 (by norm_num) (by decide)
        · exact nN 7 4 (by norm_num) (by decide)
        · exact nN 8 4 (by norm_num) (by decide)
        · exact e9
        )
    · -- 3->2
      obtain ⟨w, e0, hwlt, hwne, hwN⟩ := ex 0 (by norm_num) (by decide)
      interval_cases w
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · -- 0->1
        exact leaf M [1, 5, 3, 2, 9, 0, 2, 3, 4, 8] [0, 1, 5] [2, 3, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact e3
          · exact nN 4 9 (by norm_num) (by decide)
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          · exact e9
          )
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · -- 0->4
        exact leaf M [4, 5, 3, 2, 1, 0, 2, 3, 0, 0] [0, 1, 4, 5] [2, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 4 1 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact e3
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          )
      · -- 0->5
        exact leaf M [5, 5, 3, 2, 9, 0, 2, 3, 4, 8] [0, 1, 5] [2, 3, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact e3
          · exact nN 4 9 (by norm_num) (by decide)
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          · exact e9
          )
      · -- 0->6
        exact leaf M [6, 6, 3, 2, 9, 2, 0, 3, 4, 8] [0, 1, 6] [2, 3, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 6 (by norm_num) (by decide)
          · exact nN 6 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact e3
          · exact nN 4 9 (by norm_num) (by decide)
          · exact nN 5 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          · exact e9
          )
      · -- 0->7
        exact leaf M [7, 5, 3, 2, 1, 0, 2, 4, 0, 0] [0, 1, 4, 5, 7] [2, 3, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 4 1 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 7 4 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact e3
          · exact nN 6 2 (by norm_num) (by decide)
          )
      · -- 0->8
        exact leaf M [8, 5, 3, 2, 0, 0, 2, 3, 1, 0] [0, 1, 5, 8] [2, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 8 1 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact e3
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          )
      · -- 0->9
        exact leaf M [9, 5, 3, 2, 0, 0, 2, 3, 0, 0] [0, 1, 5, 9] [2, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 9 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact e3
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          )
    · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
    · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
    · -- 3->5
      exact leaf M [3, 5, 7, 5, 9, 0, 2, 4, 4, 8] [0, 1, 3, 5] [2, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
        intro x hx
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact nN 0 3 (by norm_num) (by decide)
        · exact nN 1 5 (by norm_num) (by decide)
        · exact e3
        · exact nN 5 0 (by norm_num) (by decide)
        · exact nN 2 7 (by norm_num) (by decide)
        · exact nN 4 9 (by norm_num) (by decide)
        · exact nN 6 2 (by norm_num) (by decide)
        · exact nN 7 4 (by norm_num) (by decide)
        · exact nN 8 4 (by norm_num) (by decide)
        · exact e9
        )
    · -- 3->6
      exact leaf M [3, 6, 7, 6, 9, 2, 0, 4, 4, 8] [0, 1, 3, 6] [2, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
        intro x hx
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact nN 0 3 (by norm_num) (by decide)
        · exact nN 1 6 (by norm_num) (by decide)
        · exact e3
        · exact nN 6 0 (by norm_num) (by decide)
        · exact nN 2 7 (by norm_num) (by decide)
        · exact nN 4 9 (by norm_num) (by decide)
        · exact nN 5 2 (by norm_num) (by decide)
        · exact nN 7 4 (by norm_num) (by decide)
        · exact nN 8 4 (by norm_num) (by decide)
        · exact e9
        )
    · -- 3->7
      obtain ⟨w, e0, hwlt, hwne, hwN⟩ := ex 0 (by norm_num) (by decide)
      interval_cases w
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · -- 0->1
        exact leaf M [1, 5, 3, 4, 9, 0, 2, 3, 4, 8] [0, 1, 5] [2, 3, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact nN 4 9 (by norm_num) (by decide)
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          · exact e9
          )
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · -- 0->4
        exact leaf M [4, 5, 3, 7, 1, 0, 2, 3, 0, 0] [0, 1, 4, 5] [2, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 4 1 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact e3
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          )
      · -- 0->5
        exact leaf M [5, 5, 3, 4, 9, 0, 2, 3, 4, 8] [0, 1, 5] [2, 3, 4, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact nN 4 9 (by norm_num) (by decide)
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          · exact e9
          )
      · -- 0->6
        exact leaf M [6, 6, 3, 4, 9, 2, 0, 3, 4, 8] [0, 1, 6] [2, 3, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 6 (by norm_num) (by decide)
          · exact nN 6 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact nN 4 9 (by norm_num) (by decide)
          · exact nN 5 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          · exact e9
          )
      · -- 0->7
        obtain ⟨w, e6, hwlt, hwne, hwN⟩ := ex 6 (by norm_num) (by decide)
        interval_cases w
        · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
        · -- 6->1
          exact leaf M [2, 6, 3, 4, 9, 0, 1, 3, 4, 0] [1, 6] [0, 2, 3, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact nN 4 9 (by norm_num) (by decide)
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact nN 8 4 (by norm_num) (by decide)
            · exact nN 9 0 (by norm_num) (by decide)
            )
        · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
        · -- 6->3
          exact leaf M [2, 6, 7, 8, 9, 0, 3, 4, 1, 0] [1, 3, 6, 8] [0, 2, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact nN 3 8 (by norm_num) (by decide)
            · exact e6
            · exact nN 8 1 (by norm_num) (by decide)
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 7 (by norm_num) (by decide)
            · exact nN 4 9 (by norm_num) (by decide)
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 4 (by norm_num) (by decide)
            · exact nN 9 0 (by norm_num) (by decide)
            )
        · -- 6->4
          exact leaf M [2, 6, 3, 7, 1, 0, 4, 3, 0, 0] [1, 4, 6] [0, 2, 3, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact nN 4 1 (by norm_num) (by decide)
            · exact e6
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact e3
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact nN 9 0 (by norm_num) (by decide)
            )
        · -- 6->5
          exact leaf M [2, 5, 3, 4, 9, 6, 5, 3, 4, 0] [1, 5, 6] [0, 2, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 5 (by norm_num) (by decide)
            · exact nN 5 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact nN 4 9 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact nN 8 4 (by norm_num) (by decide)
            · exact nN 9 0 (by norm_num) (by decide)
            )
        · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
        · -- 6->7
          obtain ⟨w, e2, hwlt, hwne, hwN⟩ := ex 2 (by norm_num) (by decide)
          interval_cases w
          · -- 2->0
            exact leaf M [2, 6, 0, 7, 9, 0, 7, 3, 4, 0] [1, 3, 6, 7] [0, 2, 4, 5, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact e3
              · exact e6
              · exact nN 7 3 (by norm_num) (by decide)
              · exact nN 0 2 (by norm_num) (by decide)
              · exact e2
              · exact nN 4 9 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 8 4 (by norm_num) (by decide)
              · exact nN 9 0 (by norm_num) (by decide)
              )
          · -- 2->1
            obtain ⟨w, e7, hwlt, hwne, hwN⟩ := ex 7 (by norm_num) (by decide)
            interval_cases w
            · -- 7->0
              exact leaf M [7, 5, 3, 4, 9, 0, 2, 0, 4, 8] [0, 1, 5, 7] [2, 3, 4, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
                intro x hx
                simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact e0
                · exact nN 1 5 (by norm_num) (by decide)
                · exact nN 5 0 (by norm_num) (by decide)
                · exact e7
                · exact nN 2 3 (by norm_num) (by decide)
                · exact nN 3 4 (by norm_num) (by decide)
                · exact nN 4 9 (by norm_num) (by decide)
                · exact nN 6 2 (by norm_num) (by decide)
                · exact nN 8 4 (by norm_num) (by decide)
                · exact e9
                )
            · -- 7->1
              exact leaf M [2, 6, 3, 4, 9, 0, 7, 1, 4, 0] [1, 6, 7] [0, 2, 3, 4, 5, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
                intro x hx
                simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact nN 1 6 (by norm_num) (by decide)
                · exact e6
                · exact e7
                · exact nN 0 2 (by norm_num) (by decide)
                · exact nN 2 3 (by norm_num) (by decide)
                · exact nN 3 4 (by norm_num) (by decide)
                · exact nN 4 9 (by norm_num) (by decide)
                · exact nN 5 0 (by norm_num) (by decide)
                · exact nN 8 4 (by norm_num) (by decide)
                · exact nN 9 0 (by norm_num) (by decide)
                )
            · -- 7->2
              exact leaf M [3, 5, 7, 4, 1, 0, 2, 2, 0, 0] [0, 1, 3, 4, 5] [2, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by
                intro x hx
                simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact nN 0 3 (by norm_num) (by decide)
                · exact nN 1 5 (by norm_num) (by decide)
                · exact nN 3 4 (by norm_num) (by decide)
                · exact nN 4 1 (by norm_num) (by decide)
                · exact nN 5 0 (by norm_num) (by decide)
                · exact nN 2 7 (by norm_num) (by decide)
                · exact nN 6 2 (by norm_num) (by decide)
                · exact e7
                )
            · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
            · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
            · -- 7->5
              exact leaf M [7, 5, 3, 4, 9, 0, 2, 5, 4, 8] [0, 1, 5, 7] [2, 3, 4, 6, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
                intro x hx
                simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact e0
                · exact nN 1 5 (by norm_num) (by decide)
                · exact nN 5 0 (by norm_num) (by decide)
                · exact e7
                · exact nN 2 3 (by norm_num) (by decide)
                · exact nN 3 4 (by norm_num) (by decide)
                · exact nN 4 9 (by norm_num) (by decide)
                · exact nN 6 2 (by norm_num) (by decide)
                · exact nN 8 4 (by norm_num) (by decide)
                · exact e9
                )
            · -- 7->6
              exact leaf M [2, 6, 3, 4, 9, 0, 7, 6, 4, 0] [1, 6, 7] [0, 2, 3, 4, 5, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
                intro x hx
                simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact nN 1 6 (by norm_num) (by decide)
                · exact e6
                · exact e7
                · exact nN 0 2 (by norm_num) (by decide)
                · exact nN 2 3 (by norm_num) (by decide)
                · exact nN 3 4 (by norm_num) (by decide)
                · exact nN 4 9 (by norm_num) (by decide)
                · exact nN 5 0 (by norm_num) (by decide)
                · exact nN 8 4 (by norm_num) (by decide)
                · exact nN 9 0 (by norm_num) (by decide)
                )
            · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
            · -- 7->8
              exact leaf M [2, 6, 3, 4, 9, 0, 7, 8, 1, 0] [1, 6, 7, 8] [0, 2, 3, 4, 5, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
                intro x hx
                simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact nN 1 6 (by norm_num) (by decide)
                · exact e6
                · exact e7
                · exact nN 8 1 (by norm_num) (by decide)
                · exact nN 0 2 (by norm_num) (by decide)
                · exact nN 2 3 (by norm_num) (by decide)
                · exact nN 3 4 (by norm_num) (by decide)
                · exact nN 4 9 (by norm_num) (by decide)
                · exact nN 5 0 (by norm_num) (by decide)
                · exact nN 9 0 (by norm_num) (by decide)
                )
            · -- 7->9
              obtain ⟨w, e4, hwlt, hwne, hwN⟩ := ex 4 (by norm_num) (by decide)
              interval_cases w
              · -- 4->0
                exact leaf M [2, 6, 3, 4, 0, 0, 7, 9, 4, 1] [1, 6, 7, 9] [0, 2, 3, 4, 5, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
                  intro x hx
                  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact nN 1 6 (by norm_num) (by decide)
                  · exact e6
                  · exact e7
                  · exact nN 9 1 (by norm_num) (by decide)
                  · exact nN 0 2 (by norm_num) (by decide)
                  · exact nN 2 3 (by norm_num) (by decide)
                  · exact nN 3 4 (by norm_num) (by decide)
                  · exact e4
                  · exact nN 5 0 (by norm_num) (by decide)
                  · exact nN 8 4 (by norm_num) (by decide)
                  )
              · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
              · -- 4->2
                exact leaf M [2, 6, 3, 4, 2, 0, 7, 9, 4, 1] [1, 6, 7, 9] [0, 2, 3, 4, 5, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
                  intro x hx
                  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact nN 1 6 (by norm_num) (by decide)
                  · exact e6
                  · exact e7
                  · exact nN 9 1 (by norm_num) (by decide)
                  · exact nN 0 2 (by norm_num) (by decide)
                  · exact nN 2 3 (by norm_num) (by decide)
                  · exact nN 3 4 (by norm_num) (by decide)
                  · exact e4
                  · exact nN 5 0 (by norm_num) (by decide)
                  · exact nN 8 4 (by norm_num) (by decide)
                  )
              · -- 4->3
                exact leaf M [2, 6, 3, 4, 3, 0, 7, 9, 4, 1] [1, 6, 7, 9] [0, 2, 3, 4, 5, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
                  intro x hx
                  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact nN 1 6 (by norm_num) (by decide)
                  · exact e6
                  · exact e7
                  · exact nN 9 1 (by norm_num) (by decide)
                  · exact nN 0 2 (by norm_num) (by decide)
                  · exact nN 2 3 (by norm_num) (by decide)
                  · exact nN 3 4 (by norm_num) (by decide)
                  · exact e4
                  · exact nN 5 0 (by norm_num) (by decide)
                  · exact nN 8 4 (by norm_num) (by decide)
                  )
              · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
              · -- 4->5
                exact leaf M [2, 6, 3, 4, 5, 0, 7, 9, 4, 1] [1, 6, 7, 9] [0, 2, 3, 4, 5, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
                  intro x hx
                  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact nN 1 6 (by norm_num) (by decide)
                  · exact e6
                  · exact e7
                  · exact nN 9 1 (by norm_num) (by decide)
                  · exact nN 0 2 (by norm_num) (by decide)
                  · exact nN 2 3 (by norm_num) (by decide)
                  · exact nN 3 4 (by norm_num) (by decide)
                  · exact e4
                  · exact nN 5 0 (by norm_num) (by decide)
                  · exact nN 8 4 (by norm_num) (by decide)
                  )
              · -- 4->6
                exact leaf M [3, 5, 7, 8, 6, 0, 2, 4, 1, 0] [0, 1, 3, 5, 8] [2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by
                  intro x hx
                  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact nN 0 3 (by norm_num) (by decide)
                  · exact nN 1 5 (by norm_num) (by decide)
                  · exact nN 3 8 (by norm_num) (by decide)
                  · exact nN 5 0 (by norm_num) (by decide)
                  · exact nN 8 1 (by norm_num) (by decide)
                  · exact nN 2 7 (by norm_num) (by decide)
                  · exact e4
                  · exact nN 6 2 (by norm_num) (by decide)
                  · exact nN 7 4 (by norm_num) (by decide)
                  )
              · -- 4->7
                exact leaf M [3, 5, 7, 8, 7, 0, 2, 4, 1, 0] [0, 1, 3, 5, 8] [2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by
                  intro x hx
                  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact nN 0 3 (by norm_num) (by decide)
                  · exact nN 1 5 (by norm_num) (by decide)
                  · exact nN 3 8 (by norm_num) (by decide)
                  · exact nN 5 0 (by norm_num) (by decide)
                  · exact nN 8 1 (by norm_num) (by decide)
                  · exact nN 2 7 (by norm_num) (by decide)
                  · exact e4
                  · exact nN 6 2 (by norm_num) (by decide)
                  · exact nN 7 4 (by norm_num) (by decide)
                  )
              · -- 4->8
                exact leaf M [2, 6, 3, 4, 8, 0, 7, 9, 4, 1] [1, 6, 7, 9] [0, 2, 3, 4, 5, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
                  intro x hx
                  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact nN 1 6 (by norm_num) (by decide)
                  · exact e6
                  · exact e7
                  · exact nN 9 1 (by norm_num) (by decide)
                  · exact nN 0 2 (by norm_num) (by decide)
                  · exact nN 2 3 (by norm_num) (by decide)
                  · exact nN 3 4 (by norm_num) (by decide)
                  · exact e4
                  · exact nN 5 0 (by norm_num) (by decide)
                  · exact nN 8 4 (by norm_num) (by decide)
                  )
              · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
          · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
          · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
          · -- 2->4
            exact leaf M [2, 6, 4, 7, 9, 0, 7, 3, 4, 0] [1, 3, 6, 7] [0, 2, 4, 5, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact e3
              · exact e6
              · exact nN 7 3 (by norm_num) (by decide)
              · exact nN 0 2 (by norm_num) (by decide)
              · exact e2
              · exact nN 4 9 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 8 4 (by norm_num) (by decide)
              · exact nN 9 0 (by norm_num) (by decide)
              )
          · -- 2->5
            exact leaf M [2, 6, 5, 7, 9, 0, 7, 3, 4, 0] [1, 3, 6, 7] [0, 2, 4, 5, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact e3
              · exact e6
              · exact nN 7 3 (by norm_num) (by decide)
              · exact nN 0 2 (by norm_num) (by decide)
              · exact e2
              · exact nN 4 9 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 8 4 (by norm_num) (by decide)
              · exact nN 9 0 (by norm_num) (by decide)
              )
          · -- 2->6
            exact leaf M [3, 5, 6, 4, 1, 0, 2, 0, 0, 0] [0, 1, 3, 4, 5] [2, 6] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 0 3 (by norm_num) (by decide)
              · exact nN 1 5 (by norm_num) (by decide)
              · exact nN 3 4 (by norm_num) (by decide)
              · exact nN 4 1 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact e2
              · exact nN 6 2 (by norm_num) (by decide)
              )
          · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
          · -- 2->8
            exact leaf M [2, 6, 8, 7, 9, 0, 7, 3, 4, 0] [1, 3, 6, 7] [0, 2, 4, 5, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact e3
              · exact e6
              · exact nN 7 3 (by norm_num) (by decide)
              · exact nN 0 2 (by norm_num) (by decide)
              · exact e2
              · exact nN 4 9 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 8 4 (by norm_num) (by decide)
              · exact nN 9 0 (by norm_num) (by decide)
              )
          · -- 2->9
            exact leaf M [2, 6, 9, 7, 9, 0, 7, 3, 4, 0] [1, 3, 6, 7] [0, 2, 4, 5, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
              intro x hx
              simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact nN 1 6 (by norm_num) (by decide)
              · exact e3
              · exact e6
              · exact nN 7 3 (by norm_num) (by decide)
              · exact nN 0 2 (by norm_num) (by decide)
              · exact e2
              · exact nN 4 9 (by norm_num) (by decide)
              · exact nN 5 0 (by norm_num) (by decide)
              · exact nN 8 4 (by norm_num) (by decide)
              · exact nN 9 0 (by norm_num) (by decide)
              )
        · -- 6->8
          exact leaf M [2, 6, 3, 4, 9, 0, 8, 3, 1, 0] [1, 6, 8] [0, 2, 3, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 8 1 (by norm_num) (by decide)
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact nN 4 9 (by norm_num) (by decide)
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact nN 9 0 (by norm_num) (by decide)
            )
        · -- 6->9
          exact leaf M [2, 6, 3, 7, 0, 0, 9, 3, 0, 1] [1, 6, 9] [0, 2, 3, 5, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 9 1 (by norm_num) (by decide)
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact e3
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            )
      · -- 0->8
        exact leaf M [8, 5, 3, 7, 0, 0, 2, 3, 1, 0] [0, 1, 5, 8] [2, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 8 1 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact e3
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          )
      · -- 0->9
        exact leaf M [9, 5, 3, 7, 0, 0, 2, 3, 0, 0] [0, 1, 5, 9] [2, 3, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact e0
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 9 0 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact e3
          · exact nN 6 2 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          )
    · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
    · -- 3->9
      obtain ⟨w, e6, hwlt, hwne, hwN⟩ := ex 6 (by norm_num) (by decide)
      interval_cases w
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · -- 6->1
        exact leaf M [2, 6, 3, 4, 9, 0, 1, 3, 4, 0] [1, 6] [0, 2, 3, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact nN 1 6 (by norm_num) (by decide)
          · exact e6
          · exact nN 0 2 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact nN 4 9 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          · exact nN 9 0 (by norm_num) (by decide)
          )
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · -- 6->3
        exact leaf M [2, 6, 7, 8, 9, 0, 3, 4, 1, 0] [1, 3, 6, 8] [0, 2, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact nN 1 6 (by norm_num) (by decide)
          · exact nN 3 8 (by norm_num) (by decide)
          · exact e6
          · exact nN 8 1 (by norm_num) (by decide)
          · exact nN 0 2 (by norm_num) (by decide)
          · exact nN 2 7 (by norm_num) (by decide)
          · exact nN 4 9 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 7 4 (by norm_num) (by decide)
          · exact nN 9 0 (by norm_num) (by decide)
          )
      · -- 6->4
        exact leaf M [2, 6, 3, 9, 1, 0, 4, 3, 0, 0] [1, 4, 6] [0, 2, 3, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact nN 1 6 (by norm_num) (by decide)
          · exact nN 4 1 (by norm_num) (by decide)
          · exact e6
          · exact nN 0 2 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact e3
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact nN 9 0 (by norm_num) (by decide)
          )
      · -- 6->5
        exact leaf M [2, 5, 3, 4, 9, 6, 5, 3, 4, 0] [1, 5, 6] [0, 2, 3, 4, 7, 8, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact nN 1 5 (by norm_num) (by decide)
          · exact nN 5 6 (by norm_num) (by decide)
          · exact e6
          · exact nN 0 2 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact nN 4 9 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact nN 8 4 (by norm_num) (by decide)
          · exact nN 9 0 (by norm_num) (by decide)
          )
      · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
      · -- 6->7
        exact leaf M [2, 6, 3, 9, 1, 0, 7, 4, 0, 0] [1, 4, 6, 7] [0, 2, 3, 5, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact nN 1 6 (by norm_num) (by decide)
          · exact nN 4 1 (by norm_num) (by decide)
          · exact e6
          · exact nN 7 4 (by norm_num) (by decide)
          · exact nN 0 2 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact e3
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 9 0 (by norm_num) (by decide)
          )
      · -- 6->8
        exact leaf M [2, 6, 3, 4, 9, 0, 8, 3, 1, 0] [1, 6, 8] [0, 2, 3, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide) (by decide) (by
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact nN 1 6 (by norm_num) (by decide)
          · exact e6
          · exact nN 8 1 (by norm_num) (by decide)
          · exact nN 0 2 (by norm_num) (by decide)
          · exact nN 2 3 (by norm_num) (by decide)
          · exact nN 3 4 (by norm_num) (by decide)
          · exact nN 4 9 (by norm_num) (by decide)
          · exact nN 5 0 (by norm_num) (by decide)
          · exact nN 7 3 (by norm_num) (by decide)
          · exact nN 9 0 (by norm_num) (by decide)
          )
      · -- 6->9
        obtain ⟨w, e4, hwlt, hwne, hwN⟩ := ex 4 (by norm_num) (by decide)
        interval_cases w
        · -- 4->0
          exact leaf M [2, 6, 3, 4, 0, 0, 9, 3, 4, 1] [1, 6, 9] [0, 2, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 9 1 (by norm_num) (by decide)
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact e4
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact nN 8 4 (by norm_num) (by decide)
            )
        · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
        · -- 4->2
          exact leaf M [2, 6, 3, 4, 2, 0, 9, 3, 4, 1] [1, 6, 9] [0, 2, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 9 1 (by norm_num) (by decide)
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact e4
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact nN 8 4 (by norm_num) (by decide)
            )
        · -- 4->3
          exact leaf M [2, 6, 3, 4, 3, 0, 9, 3, 4, 1] [1, 6, 9] [0, 2, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 9 1 (by norm_num) (by decide)
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact e4
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact nN 8 4 (by norm_num) (by decide)
            )
        · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
        · -- 4->5
          exact leaf M [2, 6, 3, 4, 5, 0, 9, 3, 4, 1] [1, 6, 9] [0, 2, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 9 1 (by norm_num) (by decide)
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact e4
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact nN 8 4 (by norm_num) (by decide)
            )
        · -- 4->6
          exact leaf M [3, 5, 7, 8, 6, 0, 2, 4, 1, 0] [0, 1, 3, 5, 8] [2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 0 3 (by norm_num) (by decide)
            · exact nN 1 5 (by norm_num) (by decide)
            · exact nN 3 8 (by norm_num) (by decide)
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 8 1 (by norm_num) (by decide)
            · exact nN 2 7 (by norm_num) (by decide)
            · exact e4
            · exact nN 6 2 (by norm_num) (by decide)
            · exact nN 7 4 (by norm_num) (by decide)
            )
        · -- 4->7
          exact leaf M [2, 6, 3, 4, 7, 0, 9, 3, 4, 1] [1, 6, 9] [0, 2, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 9 1 (by norm_num) (by decide)
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact e4
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact nN 8 4 (by norm_num) (by decide)
            )
        · -- 4->8
          exact leaf M [2, 6, 3, 4, 8, 0, 9, 3, 4, 1] [1, 6, 9] [0, 2, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide) (by decide) (by
            intro x hx
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact nN 1 6 (by norm_num) (by decide)
            · exact e6
            · exact nN 9 1 (by norm_num) (by decide)
            · exact nN 0 2 (by norm_num) (by decide)
            · exact nN 2 3 (by norm_num) (by decide)
            · exact nN 3 4 (by norm_num) (by decide)
            · exact e4
            · exact nN 5 0 (by norm_num) (by decide)
            · exact nN 7 3 (by norm_num) (by decide)
            · exact nN 8 4 (by norm_num) (by decide)
            )
        · first | exact absurd rfl hwne | exact (hwN (by decide)).elim
  · first | exact absurd rfl hwne | exact (hwN (by decide)).elim

end PEqualNP.Outside.L_lib_28953_aux

theorem PEqualNP.Outside.L_lib_28953 : let N : List (List ℕ) := [[2, 3], [5, 6], [3, 7], [4, 8], [1, 9], [0, 2, 6], [0, 2], [3, 4], [1, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hlen hM
  exact PEqualNP.Outside.L_lib_28953_aux.main M hlen hM
