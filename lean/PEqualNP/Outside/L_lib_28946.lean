import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Logic.Function.Iterate
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28946_aux

theorem extra (l n : List ℕ) (h : 3 ≤ l.toFinset.card) (hn : n.length ≤ 2) : ∃ x ∈ l, x ∉ n := by
  by_contra hc
  push_neg at hc
  have hs : l.toFinset ⊆ n.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact hc x hx
  have h1 := Finset.card_le_card hs
  have h2 := List.toFinset_card_le n
  omega

theorem iter_mem (s : ℕ → ℕ) (R : List ℕ) (x : ℕ) (hx : x ∈ R) (h : ∀ v ∈ R, s v ∈ R) :
    ∀ i : ℕ, s^[i] x ∈ R := by
  intro i
  induction i with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact h _ ih

theorem finish (M : List (List ℕ)) (s t : ℕ → ℕ) (R S : List ℕ) (h3 : 3 ∈ R) (h8 : 8 ∈ S)
    (hR : ∀ v ∈ R, s v ∈ R) (hS : ∀ v ∈ S, t v ∈ S)
    (hMR : ∀ v ∈ R, s v ∈ M.getD v []) (hMS : ∀ v ∈ S, t v ∈ M.getD v [])
    (hd : ∀ a ∈ R, ∀ b ∈ S, a ≠ b) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  refine ⟨fun i => s^[i] 3, fun i => t^[i] 8, rfl, rfl, fun i => ?_, fun i j => ?_⟩
  · simp only [Function.iterate_succ_apply']
    exact ⟨hMR _ (iter_mem s R 3 h3 hR i), hMS _ (iter_mem t S 8 h8 hS i)⟩
  · exact hd _ (iter_mem s R 3 h3 hR i) _ (iter_mem t S 8 h8 hS j)

theorem main (M : List (List ℕ))
    (h : ∀ v : ℕ, v < 10 → (∀ w ∈ ([[3, 4, 5, 6, 7], [2, 8], [0, 9], [1, 2, 4, 5, 6, 7], [1, 2, 5, 6, 7], [1, 2, 6, 7], [1, 2, 7], [1, 2], [0, 2], [0, 1]] : List (List ℕ)).getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have arc : ∀ v w, v < 10 → w ∈ ([[3, 4, 5, 6, 7], [2, 8], [0, 9], [1, 2, 4, 5, 6, 7], [1, 2, 5, 6, 7], [1, 2, 6, 7], [1, 2, 7], [1, 2], [0, 2], [0, 1]] : List (List ℕ)).getD v [] → w ∈ M.getD v [] :=
    fun v w hv hw => (h v hv).1 w hw
  obtain ⟨x, hx, hxn⟩ := extra _ (([[3, 4, 5, 6, 7], [2, 8], [0, 9], [1, 2, 4, 5, 6, 7], [1, 2, 5, 6, 7], [1, 2, 6, 7], [1, 2, 7], [1, 2], [0, 2], [0, 1]] : List (List ℕ)).getD 1 []) (h 1 (by norm_num)).2.2 (by decide)
  obtain ⟨hx10, hx1⟩ := (h 1 (by norm_num)).2.1 x hx
  interval_cases x
  · obtain ⟨y, hy, hyn⟩ := extra _ (([[3, 4, 5, 6, 7], [2, 8], [0, 9], [1, 2, 4, 5, 6, 7], [1, 2, 5, 6, 7], [1, 2, 6, 7], [1, 2, 7], [1, 2], [0, 2], [0, 1]] : List (List ℕ)).getD 9 []) (h 9 (by norm_num)).2.2 (by decide)
    obtain ⟨hy10, hy9⟩ := (h 9 (by norm_num)).2.1 y hy
    interval_cases y
    · exact absurd (by decide) hyn
    · exact absurd (by decide) hyn
    · exact finish M (fun v => [3, 0, 0, 1, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 9, 0, 0, 0, 0, 0, 2, 2].getD v 0) [3, 1, 0] [8, 2, 9] (by decide) (by decide) (by decide) (by decide)
        (List.forall_mem_cons.2 ⟨arc 3 1 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hx, (List.forall_mem_cons.2 ⟨arc 0 3 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)
        (List.forall_mem_cons.2 ⟨arc 8 2 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 2 9 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hy, (fun _ hh => by simp at hh)⟩)⟩)⟩) (by decide)
    · exact finish M (fun v => [0, 0, 9, 2, 0, 0, 0, 0, 0, 3].getD v 0) (fun v => [4, 8, 0, 0, 1, 0, 0, 0, 0, 0].getD v 0) [3, 2, 9] [8, 0, 4, 1] (by decide) (by decide) (by decide) (by decide)
        (List.forall_mem_cons.2 ⟨arc 3 2 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 2 9 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hy, (fun _ hh => by simp at hh)⟩)⟩)⟩)
        (List.forall_mem_cons.2 ⟨arc 8 0 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 0 4 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 4 1 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 1 8 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)⟩) (by decide)
    · exact finish M (fun v => [3, 0, 0, 1, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 9, 0, 2, 0, 0, 0, 2, 4].getD v 0) [3, 1, 0] [8, 2, 9, 4] (by decide) (by decide) (by decide) (by decide)
        (List.forall_mem_cons.2 ⟨arc 3 1 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hx, (List.forall_mem_cons.2 ⟨arc 0 3 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)
        (List.forall_mem_cons.2 ⟨arc 8 2 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 2 9 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hy, (List.forall_mem_cons.2 ⟨arc 4 2 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)⟩) (by decide)
    · exact finish M (fun v => [3, 0, 0, 1, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 9, 0, 0, 2, 0, 0, 2, 5].getD v 0) [3, 1, 0] [8, 2, 9, 5] (by decide) (by decide) (by decide) (by decide)
        (List.forall_mem_cons.2 ⟨arc 3 1 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hx, (List.forall_mem_cons.2 ⟨arc 0 3 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)
        (List.forall_mem_cons.2 ⟨arc 8 2 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 2 9 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hy, (List.forall_mem_cons.2 ⟨arc 5 2 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)⟩) (by decide)
    · exact finish M (fun v => [3, 0, 0, 1, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 9, 0, 0, 0, 2, 0, 2, 6].getD v 0) [3, 1, 0] [8, 2, 9, 6] (by decide) (by decide) (by decide) (by decide)
        (List.forall_mem_cons.2 ⟨arc 3 1 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hx, (List.forall_mem_cons.2 ⟨arc 0 3 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)
        (List.forall_mem_cons.2 ⟨arc 8 2 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 2 9 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hy, (List.forall_mem_cons.2 ⟨arc 6 2 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)⟩) (by decide)
    · exact finish M (fun v => [3, 0, 0, 1, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 9, 0, 0, 0, 0, 2, 2, 7].getD v 0) [3, 1, 0] [8, 2, 9, 7] (by decide) (by decide) (by decide) (by decide)
        (List.forall_mem_cons.2 ⟨arc 3 1 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hx, (List.forall_mem_cons.2 ⟨arc 0 3 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)
        (List.forall_mem_cons.2 ⟨arc 8 2 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 2 9 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hy, (List.forall_mem_cons.2 ⟨arc 7 2 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)⟩) (by decide)
    · exact finish M (fun v => [3, 0, 0, 1, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) [3, 1, 0] [8, 2, 9] (by decide) (by decide) (by decide) (by decide)
        (List.forall_mem_cons.2 ⟨arc 3 1 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hx, (List.forall_mem_cons.2 ⟨arc 0 3 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)
        (List.forall_mem_cons.2 ⟨arc 8 2 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 2 9 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hy, (fun _ hh => by simp at hh)⟩)⟩)⟩) (by decide)
    · exact absurd rfl hy9
  · exact absurd rfl hx1
  · exact absurd (by decide) hxn
  · exact finish M (fun v => [0, 3, 0, 1, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [4, 0, 0, 0, 2, 0, 0, 0, 0, 0].getD v 0) [3, 1] [8, 0, 4, 2] (by decide) (by decide) (by decide) (by decide)
      (List.forall_mem_cons.2 ⟨arc 3 1 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hx, (fun _ hh => by simp at hh)⟩)⟩)
      (List.forall_mem_cons.2 ⟨arc 8 0 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 0 4 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 4 2 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 2 0 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)⟩) (by decide)
  · exact finish M (fun v => [0, 4, 0, 1, 1, 0, 0, 0, 0, 0].getD v 0) (fun v => [5, 0, 0, 0, 0, 2, 0, 0, 0, 0].getD v 0) [3, 1, 4] [8, 0, 5, 2] (by decide) (by decide) (by decide) (by decide)
      (List.forall_mem_cons.2 ⟨arc 3 1 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hx, (List.forall_mem_cons.2 ⟨arc 4 1 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)
      (List.forall_mem_cons.2 ⟨arc 8 0 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 0 5 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 5 2 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 2 0 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)⟩) (by decide)
  · exact finish M (fun v => [0, 5, 0, 1, 0, 1, 0, 0, 0, 0].getD v 0) (fun v => [4, 0, 0, 0, 2, 0, 0, 0, 0, 0].getD v 0) [3, 1, 5] [8, 0, 4, 2] (by decide) (by decide) (by decide) (by decide)
      (List.forall_mem_cons.2 ⟨arc 3 1 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hx, (List.forall_mem_cons.2 ⟨arc 5 1 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)
      (List.forall_mem_cons.2 ⟨arc 8 0 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 0 4 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 4 2 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 2 0 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)⟩) (by decide)
  · exact finish M (fun v => [0, 6, 0, 1, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [4, 0, 0, 0, 2, 0, 0, 0, 0, 0].getD v 0) [3, 1, 6] [8, 0, 4, 2] (by decide) (by decide) (by decide) (by decide)
      (List.forall_mem_cons.2 ⟨arc 3 1 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hx, (List.forall_mem_cons.2 ⟨arc 6 1 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)
      (List.forall_mem_cons.2 ⟨arc 8 0 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 0 4 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 4 2 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 2 0 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)⟩) (by decide)
  · exact finish M (fun v => [0, 7, 0, 1, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [4, 0, 0, 0, 2, 0, 0, 0, 0, 0].getD v 0) [3, 1, 7] [8, 0, 4, 2] (by decide) (by decide) (by decide) (by decide)
      (List.forall_mem_cons.2 ⟨arc 3 1 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hx, (List.forall_mem_cons.2 ⟨arc 7 1 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)
      (List.forall_mem_cons.2 ⟨arc 8 0 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 0 4 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 4 2 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 2 0 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)⟩) (by decide)
  · exact absurd (by decide) hxn
  · exact finish M (fun v => [0, 9, 0, 1, 0, 0, 0, 0, 0, 1].getD v 0) (fun v => [4, 0, 0, 0, 2, 0, 0, 0, 0, 0].getD v 0) [3, 1, 9] [8, 0, 4, 2] (by decide) (by decide) (by decide) (by decide)
      (List.forall_mem_cons.2 ⟨arc 3 1 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨hx, (List.forall_mem_cons.2 ⟨arc 9 1 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)
      (List.forall_mem_cons.2 ⟨arc 8 0 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 0 4 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 4 2 (by norm_num) (by decide), (List.forall_mem_cons.2 ⟨arc 2 0 (by norm_num) (by decide), (fun _ hh => by simp at hh)⟩)⟩)⟩)⟩) (by decide)

end PEqualNP.Outside.L_lib_28946_aux

theorem PEqualNP.Outside.L_lib_28946 : let N : List (List ℕ) := [[3, 4, 5, 6, 7], [2, 8], [0, 9], [1, 2, 4, 5, 6, 7], [1, 2, 5, 6, 7], [1, 2, 6, 7], [1, 2, 7], [1, 2], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  exact fun M _ h => PEqualNP.Outside.L_lib_28946_aux.main M h
