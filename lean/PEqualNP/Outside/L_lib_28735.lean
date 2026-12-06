import Mathlib.Data.Finset.Card
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28735_aux

theorem key (M : List (List ℕ)) (g h : ℕ → ℕ) (S T : List ℕ)
    (hs : 1 ∈ S) (ht : 4 ∈ T) (hS : ∀ v ∈ S, g v ∈ S) (hT : ∀ v ∈ T, h v ∈ T)
    (hgM : ∀ v ∈ S, g v ∈ M.getD v []) (hhM : ∀ v ∈ T, h v ∈ M.getD v [])
    (hd : ∀ v ∈ S, v ∉ T) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hp : ∀ i, g^[i] 1 ∈ S := by
    intro i
    induction i with
    | zero => exact hs
    | succ n ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  have hq : ∀ i, h^[i] 4 ∈ T := by
    intro i
    induction i with
    | zero => exact ht
    | succ n ih => rw [Function.iterate_succ_apply']; exact hT _ ih
  refine ⟨fun i => g^[i] 1, fun i => h^[i] 4, rfl, rfl, fun i => ?_, fun i j => ?_⟩
  · simp only [Function.iterate_succ_apply']
    exact ⟨hgM _ (hp i), hhM _ (hq i)⟩
  · intro e
    have e' : g^[i] 1 = h^[j] 4 := e
    have hq' := hq j
    rw [← e'] at hq'
    exact hd _ (hp i) hq'

theorem extra (L : List ℕ) (a b v : ℕ) (ha : a ∈ L) (hb : b ∈ L) (hc : 3 ≤ L.toFinset.card)
    (hl : ∀ w ∈ L, w < 10 ∧ w ≠ v) : ∃ w ∈ L, w < 10 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b := by
  by_contra hne
  have hsub : L.toFinset ⊆ {a, b} := by
    intro w hw
    rw [List.mem_toFinset] at hw
    obtain ⟨h1, h2⟩ := hl w hw
    by_cases h3 : w = a
    · simp [h3]
    · have : w = b := by
        by_contra h4
        exact hne ⟨w, hw, h1, h2, h3, h4⟩
      simp [this]
  have h4 := Finset.card_le_card hsub
  have h5 : ({a, b} : Finset ℕ).card ≤ 2 := by
    have := Finset.card_insert_le a {b}
    simpa using this
  omega

end PEqualNP.Outside.L_lib_28735_aux

open PEqualNP.Outside.L_lib_28735_aux in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_28735 : let N : List (List ℕ) := [[1, 7], [2, 8], [3, 9], [4, 5], [5, 6], [0, 6], [0, 1], [1, 2], [2, 3], [3, 4]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  have E : ∀ v, v < 10 → ∀ a b,
      a ∈ ([[1, 7], [2, 8], [3, 9], [4, 5], [5, 6], [0, 6], [0, 1], [1, 2], [2, 3], [3, 4]] : List (List ℕ)).getD v [] →
      b ∈ ([[1, 7], [2, 8], [3, 9], [4, 5], [5, 6], [0, 6], [0, 1], [1, 2], [2, 3], [3, 4]] : List (List ℕ)).getD v [] →
      ∃ w ∈ M.getD v [], w < 10 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b := fun v hv a b ha hb =>
    extra _ a b v ((hM v hv).1 a ha) ((hM v hv).1 b hb) (hM v hv).2.2 (hM v hv).2.1
  have n01 : 1 ∈ M.getD 0 [] := (hM 0 (by decide)).1 1 (by decide)
  have n07 : 7 ∈ M.getD 0 [] := (hM 0 (by decide)).1 7 (by decide)
  have n12 : 2 ∈ M.getD 1 [] := (hM 1 (by decide)).1 2 (by decide)
  have n18 : 8 ∈ M.getD 1 [] := (hM 1 (by decide)).1 8 (by decide)
  have n23 : 3 ∈ M.getD 2 [] := (hM 2 (by decide)).1 3 (by decide)
  have n29 : 9 ∈ M.getD 2 [] := (hM 2 (by decide)).1 9 (by decide)
  have n34 : 4 ∈ M.getD 3 [] := (hM 3 (by decide)).1 4 (by decide)
  have n35 : 5 ∈ M.getD 3 [] := (hM 3 (by decide)).1 5 (by decide)
  have n45 : 5 ∈ M.getD 4 [] := (hM 4 (by decide)).1 5 (by decide)
  have n46 : 6 ∈ M.getD 4 [] := (hM 4 (by decide)).1 6 (by decide)
  have n50 : 0 ∈ M.getD 5 [] := (hM 5 (by decide)).1 0 (by decide)
  have n56 : 6 ∈ M.getD 5 [] := (hM 5 (by decide)).1 6 (by decide)
  have n60 : 0 ∈ M.getD 6 [] := (hM 6 (by decide)).1 0 (by decide)
  have n61 : 1 ∈ M.getD 6 [] := (hM 6 (by decide)).1 1 (by decide)
  have n71 : 1 ∈ M.getD 7 [] := (hM 7 (by decide)).1 1 (by decide)
  have n72 : 2 ∈ M.getD 7 [] := (hM 7 (by decide)).1 2 (by decide)
  have n82 : 2 ∈ M.getD 8 [] := (hM 8 (by decide)).1 2 (by decide)
  have n83 : 3 ∈ M.getD 8 [] := (hM 8 (by decide)).1 3 (by decide)
  have n93 : 3 ∈ M.getD 9 [] := (hM 9 (by decide)).1 3 (by decide)
  have n94 : 4 ∈ M.getD 9 [] := (hM 9 (by decide)).1 4 (by decide)
  clear hM
  obtain ⟨x4, e4, b4, c4, d4, f4⟩ := E 4 (by decide) 5 6 (by decide) (by decide)
  rcases (show x4 = 0 ∨ x4 = 1 ∨ x4 = 2 ∨ x4 = 3 ∨ x4 = 7 ∨ x4 = 8 ∨ x4 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · clear b4 c4 d4 f4
    exact key M (fun v => [0, 8, 0, 5, 0, 6, 1, 0, 3, 0].getD v 0) (fun v => [7, 0, 9, 0, 0, 0, 0, 2, 0, 4].getD v 0) [1, 3, 5, 6, 8] [0, 2, 4, 7, 9] (by decide) (by decide) (by decide) (by decide)
      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by decide)
  · clear b4 c4 d4 f4
    obtain ⟨x6, e6, b6, c6, d6, f6⟩ := E 6 (by decide) 0 1 (by decide) (by decide)
    rcases (show x6 = 2 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · clear b6 c6 d6 f6
      exact key M (fun v => [1, 8, 0, 5, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 9, 0, 6, 0, 2, 0, 0, 4].getD v 0) [0, 1, 3, 5, 8] [2, 4, 6, 9] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
        (by decide)
    · clear b6 c6 d6 f6
      obtain ⟨x9, e9, b9, c9, d9, f9⟩ := E 9 (by decide) 3 4 (by decide) (by decide)
      rcases (show x9 = 0 ∨ x9 = 1 ∨ x9 = 2 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · clear b9 c9 d9 f9
        exact key M (fun v => [1, 2, 9, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [0, 1, 2, 9] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b9 c9 d9 f9
        exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 0, 1].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [1, 2, 9] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b9 c9 d9 f9
        exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 0, 2].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [1, 2, 9] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b9 c9 d9 f9
        exact key M (fun v => [1, 2, 9, 0, 0, 0, 0, 0, 0, 5].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [0, 1, 2, 5, 9] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b9 c9 d9 f9
        obtain ⟨x8, e8, b8, c8, d8, f8⟩ := E 8 (by decide) 2 3 (by decide) (by decide)
        rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · clear b8 c8 d8 f8
          exact key M (fun v => [1, 8, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [0, 1, 8] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b8 c8 d8 f8
          exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 1, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [1, 8] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b8 c8 d8 f8
          obtain ⟨x1, e1, b1, c1, d1, f1⟩ := E 1 (by decide) 2 8 (by decide) (by decide)
          rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 7 ∨ x1 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · clear b1 c1 d1 f1
            exact key M (fun v => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [0, 1] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b1 c1 d1 f1
            obtain ⟨x2, e2, b2, c2, d2, f2⟩ := E 2 (by decide) 3 9 (by decide) (by decide)
            rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 4 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · clear b2 c2 d2 f2
              exact key M (fun v => [1, 2, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [0, 1, 2] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 1, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [1, 2] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              obtain ⟨x5, e5, b5, c5, d5, f5⟩ := E 5 (by decide) 0 6 (by decide) (by decide)
              rcases (show x5 = 1 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 3, 0, 5, 0, 1, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 4, 0, 6, 0, 0, 2, 0, 0].getD v 0) [1, 3, 5] [0, 2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                obtain ⟨x7, e7, b7, c7, d7, f7⟩ := E 7 (by decide) 1 2 (by decide) (by decide)
                rcases (show x7 = 0 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · clear b7 c7 d7 f7
                  exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b7 c7 d7 f7
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [7, 0, 0, 4, 5, 0, 0, 3, 0, 0].getD v 0) [1, 2, 6, 9] [0, 3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b7 c7 d7 f7
                  exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 4, 0, 0].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b7 c7 d7 f7
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 5, 0, 0].getD v 0) [1, 2, 6, 9] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b7 c7 d7 f7
                  exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 6, 0, 0].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b7 c7 d7 f7
                  exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 8, 4, 0].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b7 c7 d7 f7
                  exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 9, 0, 4].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [0, 0, 0, 4, 5, 3, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [0, 0, 0, 0, 5, 4, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                obtain ⟨x0, e0, b0, c0, d0, f0⟩ := E 0 (by decide) 1 7 (by decide) (by decide)
                rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 5 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 3, 0, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [2, 0, 4, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 3, 5, 7] [0, 2, 4, 6] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [3, 0, 0, 4, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [0, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 3, 0, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [4, 0, 0, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 3, 5, 7] [0, 4, 6] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [5, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 3, 0, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [6, 0, 0, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 3, 5, 7] [0, 4, 6] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 3, 0, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 6, 0, 0, 0, 4, 0].getD v 0) [1, 3, 5, 7] [0, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 3, 0, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [9, 0, 0, 0, 6, 0, 0, 0, 0, 4].getD v 0) [1, 3, 5, 7] [0, 4, 6, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [0, 0, 0, 0, 5, 8, 0, 0, 4, 0].getD v 0) [1, 2, 6, 9] [4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 3, 0, 5, 0, 9, 0, 0, 0, 3].getD v 0) (fun v => [7, 0, 4, 0, 6, 0, 0, 2, 0, 0].getD v 0) [1, 3, 5, 9] [0, 2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [1, 2, 5, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [0, 1, 2, 5] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              obtain ⟨x7, e7, b7, c7, d7, f7⟩ := E 7 (by decide) 1 2 (by decide) (by decide)
              rcases (show x7 = 0 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · clear b7 c7 d7 f7
                exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b7 c7 d7 f7
                exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 4, 5, 0, 0, 3, 0, 0].getD v 0) [1, 2, 6] [0, 3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b7 c7 d7 f7
                exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 4, 0, 0].getD v 0) [1, 2, 6] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b7 c7 d7 f7
                exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 5, 0, 0].getD v 0) [1, 2, 6] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b7 c7 d7 f7
                obtain ⟨x5, e5, b5, c5, d5, f5⟩ := E 5 (by decide) 0 6 (by decide) (by decide)
                rcases (show x5 = 1 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 3, 0, 5, 0, 1, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 6, 0, 0].getD v 0) [1, 3, 5] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 6, 0, 0].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 5, 3, 0, 0, 0, 0].getD v 0) [1, 2, 6] [3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 4, 0, 0, 0, 0].getD v 0) [1, 2, 6] [4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  obtain ⟨x0, e0, b0, c0, d0, f0⟩ := E 0 (by decide) 1 7 (by decide) (by decide)
                  rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 5 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · clear b0 c0 d0 f0
                    exact key M (fun v => [0, 3, 0, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [2, 0, 6, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 3, 5, 7] [0, 2, 4, 6] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b0 c0 d0 f0
                    exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [3, 0, 0, 4, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6] [0, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b0 c0 d0 f0
                    exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [4, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b0 c0 d0 f0
                    exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [5, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b0 c0 d0 f0
                    exact key M (fun v => [0, 3, 0, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [6, 0, 0, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 3, 5, 7] [0, 4, 6] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b0 c0 d0 f0
                    exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 4, 0].getD v 0) [1, 2, 6] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b0 c0 d0 f0
                    exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [9, 0, 0, 0, 5, 0, 0, 0, 0, 4].getD v 0) [1, 2, 6] [0, 4, 5, 9] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 8, 0, 0, 4, 0].getD v 0) [1, 2, 6] [4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 9, 0, 0, 0, 4].getD v 0) [1, 2, 6] [4, 5, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
              · clear b7 c7 d7 f7
                exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 8, 4, 0].getD v 0) [1, 2, 6] [0, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b7 c7 d7 f7
                exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 9, 0, 4].getD v 0) [1, 2, 6] [0, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 7, 0, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [1, 2, 7] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [1, 2, 8] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (by decide)
          · clear b1 c1 d1 f1
            obtain ⟨x2, e2, b2, c2, d2, f2⟩ := E 2 (by decide) 3 9 (by decide) (by decide)
            rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 4 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · clear b2 c2 d2 f2
              exact key M (fun v => [1, 2, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [0, 1, 2] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 1, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [1, 2] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              obtain ⟨x5, e5, b5, c5, d5, f5⟩ := E 5 (by decide) 0 6 (by decide) (by decide)
              rcases (show x5 = 1 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 8, 0, 5, 0, 1, 0, 0, 3, 0].getD v 0) (fun v => [7, 0, 4, 0, 6, 0, 0, 2, 0, 0].getD v 0) [1, 3, 5, 8] [0, 2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                obtain ⟨x7, e7, b7, c7, d7, f7⟩ := E 7 (by decide) 1 2 (by decide) (by decide)
                rcases (show x7 = 0 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · clear b7 c7 d7 f7
                  exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b7 c7 d7 f7
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [7, 0, 0, 4, 5, 0, 0, 3, 0, 0].getD v 0) [1, 2, 6, 9] [0, 3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b7 c7 d7 f7
                  exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 4, 0, 0].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b7 c7 d7 f7
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 5, 0, 0].getD v 0) [1, 2, 6, 9] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b7 c7 d7 f7
                  exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 6, 0, 0].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b7 c7 d7 f7
                  exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 8, 4, 0].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b7 c7 d7 f7
                  exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 9, 0, 4].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [0, 0, 0, 4, 5, 3, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [0, 0, 0, 0, 5, 4, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                obtain ⟨x0, e0, b0, c0, d0, f0⟩ := E 0 (by decide) 1 7 (by decide) (by decide)
                rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 5 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 8, 0, 5, 0, 7, 0, 1, 3, 0].getD v 0) (fun v => [2, 0, 4, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 3, 5, 7, 8] [0, 2, 4, 6] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [3, 0, 0, 4, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [0, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [4, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [5, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 3, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [6, 0, 0, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 2, 3, 5, 7] [0, 4, 6] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 4, 0].getD v 0) [1, 2, 6, 9] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 3, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [9, 0, 0, 0, 6, 0, 0, 0, 0, 4].getD v 0) [1, 2, 3, 5, 7] [0, 4, 6, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [0, 0, 0, 0, 5, 8, 0, 0, 4, 0].getD v 0) [1, 2, 6, 9] [4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 8, 0, 5, 0, 9, 0, 0, 3, 3].getD v 0) (fun v => [7, 0, 4, 0, 6, 0, 0, 2, 0, 0].getD v 0) [1, 3, 5, 8, 9] [0, 2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [1, 2, 5, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [0, 1, 2, 5] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              obtain ⟨x7, e7, b7, c7, d7, f7⟩ := E 7 (by decide) 1 2 (by decide) (by decide)
              rcases (show x7 = 0 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · clear b7 c7 d7 f7
                exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b7 c7 d7 f7
                exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 4, 5, 0, 0, 3, 0, 0].getD v 0) [1, 2, 6] [0, 3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b7 c7 d7 f7
                exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 4, 0, 0].getD v 0) [1, 2, 6] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b7 c7 d7 f7
                exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 5, 0, 0].getD v 0) [1, 2, 6] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b7 c7 d7 f7
                obtain ⟨x5, e5, b5, c5, d5, f5⟩ := E 5 (by decide) 0 6 (by decide) (by decide)
                rcases (show x5 = 1 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 3, 5, 0, 1, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 6, 0, 0].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 6, 0, 0].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 5, 3, 0, 0, 0, 0].getD v 0) [1, 2, 6] [3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 4, 0, 0, 0, 0].getD v 0) [1, 2, 6] [4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  obtain ⟨x0, e0, b0, c0, d0, f0⟩ := E 0 (by decide) 1 7 (by decide) (by decide)
                  rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 5 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · clear b0 c0 d0 f0
                    exact key M (fun v => [0, 8, 0, 5, 0, 7, 0, 1, 3, 0].getD v 0) (fun v => [2, 0, 6, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 3, 5, 7, 8] [0, 2, 4, 6] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b0 c0 d0 f0
                    exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [3, 0, 0, 4, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6] [0, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b0 c0 d0 f0
                    exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [4, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b0 c0 d0 f0
                    exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [5, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b0 c0 d0 f0
                    exact key M (fun v => [0, 2, 3, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [6, 0, 0, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 2, 3, 5, 7] [0, 4, 6] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b0 c0 d0 f0
                    exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 4, 0].getD v 0) [1, 2, 6] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b0 c0 d0 f0
                    exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [9, 0, 0, 0, 5, 0, 0, 0, 0, 4].getD v 0) [1, 2, 6] [0, 4, 5, 9] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 8, 0, 0, 4, 0].getD v 0) [1, 2, 6] [4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 9, 0, 0, 0, 4].getD v 0) [1, 2, 6] [4, 5, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
              · clear b7 c7 d7 f7
                exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 8, 4, 0].getD v 0) [1, 2, 6] [0, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b7 c7 d7 f7
                exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 9, 0, 4].getD v 0) [1, 2, 6] [0, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 7, 0, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [1, 2, 7] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [1, 2, 8] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (by decide)
          · clear b1 c1 d1 f1
            exact key M (fun v => [1, 5, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [0, 1, 5] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b1 c1 d1 f1
            exact key M (fun v => [0, 6, 0, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 3, 4, 5, 0, 0, 2, 0, 0].getD v 0) [1, 6] [0, 2, 3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b1 c1 d1 f1
            exact key M (fun v => [0, 7, 0, 0, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [1, 7] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b1 c1 d1 f1
            exact key M (fun v => [0, 9, 0, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [7, 0, 3, 4, 5, 0, 0, 2, 0, 0].getD v 0) [1, 6, 9] [0, 2, 3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
              (by decide)
        · clear b8 c8 d8 f8
          exact key M (fun v => [1, 8, 0, 0, 0, 0, 0, 0, 5, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [0, 1, 5, 8] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b8 c8 d8 f8
          exact key M (fun v => [0, 8, 0, 0, 0, 0, 1, 0, 6, 0].getD v 0) (fun v => [7, 0, 3, 4, 5, 0, 0, 2, 0, 0].getD v 0) [1, 6, 8] [0, 2, 3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b8 c8 d8 f8
          exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 1, 7, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [1, 7, 8] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b8 c8 d8 f8
          exact key M (fun v => [0, 8, 0, 0, 0, 0, 1, 0, 9, 6].getD v 0) (fun v => [7, 0, 3, 4, 5, 0, 0, 2, 0, 0].getD v 0) [1, 6, 8, 9] [0, 2, 3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
            (by decide)
      · clear b9 c9 d9 f9
        exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 1, 0, 7].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [1, 2, 7, 9] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b9 c9 d9 f9
        exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [1, 2, 8, 9] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (by decide)
    · clear b6 c6 d6 f6
      exact key M (fun v => [1, 2, 3, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 4, 0, 0, 0].getD v 0) [0, 1, 2, 3, 5] [4, 6] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
        (by decide)
    · clear b6 c6 d6 f6
      obtain ⟨x3, e3, b3, c3, d3, f3⟩ := E 3 (by decide) 4 5 (by decide) (by decide)
      rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · clear b3 c3 d3 f3
        exact key M (fun v => [1, 2, 3, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 5, 0, 0, 0].getD v 0) [0, 1, 2, 3] [4, 5, 6] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b3 c3 d3 f3
        exact key M (fun v => [0, 2, 3, 1, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 5, 0, 0, 0].getD v 0) [1, 2, 3] [4, 5, 6] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b3 c3 d3 f3
        exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 5, 0, 0, 0].getD v 0) [1, 2, 3] [4, 5, 6] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b3 c3 d3 f3
        exact key M (fun v => [0, 8, 0, 6, 0, 0, 1, 0, 3, 0].getD v 0) (fun v => [7, 0, 9, 0, 5, 0, 0, 2, 0, 4].getD v 0) [1, 3, 6, 8] [0, 2, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b3 c3 d3 f3
        exact key M (fun v => [0, 2, 3, 7, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 5, 0, 0, 0].getD v 0) [1, 2, 3, 7] [4, 5, 6] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b3 c3 d3 f3
        exact key M (fun v => [0, 8, 0, 8, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 5, 0, 0, 0].getD v 0) [1, 3, 8] [4, 5, 6] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b3 c3 d3 f3
        exact key M (fun v => [0, 2, 3, 9, 0, 0, 0, 0, 0, 3].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 5, 0, 0, 0].getD v 0) [1, 2, 3, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (by decide)
    · clear b6 c6 d6 f6
      exact key M (fun v => [1, 8, 0, 5, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 9, 0, 6, 0, 7, 2, 0, 4].getD v 0) [0, 1, 3, 5, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by decide)
    · clear b6 c6 d6 f6
      obtain ⟨x1, e1, b1, c1, d1, f1⟩ := E 1 (by decide) 2 8 (by decide) (by decide)
      rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 7 ∨ x1 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · clear b1 c1 d1 f1
        exact key M (fun v => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [0, 1] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b1 c1 d1 f1
        exact key M (fun v => [1, 3, 0, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 9, 0, 6, 0, 8, 0, 2, 4].getD v 0) [0, 1, 3, 5] [2, 4, 6, 8, 9] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b1 c1 d1 f1
        obtain ⟨x9, e9, b9, c9, d9, f9⟩ := E 9 (by decide) 3 4 (by decide) (by decide)
        rcases (show x9 = 0 ∨ x9 = 1 ∨ x9 = 2 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · clear b9 c9 d9 f9
          exact key M (fun v => [1, 2, 9, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [0, 1, 2, 9] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b9 c9 d9 f9
          exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 0, 1].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [1, 2, 9] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b9 c9 d9 f9
          exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 0, 2].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [1, 2, 9] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b9 c9 d9 f9
          exact key M (fun v => [1, 2, 9, 0, 0, 0, 0, 0, 0, 5].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [0, 1, 2, 5, 9] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b9 c9 d9 f9
          obtain ⟨x7, e7, b7, c7, d7, f7⟩ := E 7 (by decide) 1 2 (by decide) (by decide)
          rcases (show x7 = 0 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · clear b7 c7 d7 f7
            exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b7 c7 d7 f7
            exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [7, 0, 0, 4, 5, 0, 0, 3, 0, 0].getD v 0) [1, 2, 6, 9] [0, 3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b7 c7 d7 f7
            exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 4, 0, 0].getD v 0) [1, 2, 6, 9] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b7 c7 d7 f7
            exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 5, 0, 0].getD v 0) [1, 2, 6, 9] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b7 c7 d7 f7
            obtain ⟨x5, e5, b5, c5, d5, f5⟩ := E 5 (by decide) 0 6 (by decide) (by decide)
            rcases (show x5 = 1 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · clear b5 c5 d5 f5
              exact key M (fun v => [0, 2, 3, 5, 0, 1, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 6, 0, 0].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b5 c5 d5 f5
              exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 6, 0, 0].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b5 c5 d5 f5
              exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [0, 0, 0, 4, 5, 3, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b5 c5 d5 f5
              exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [0, 0, 0, 0, 5, 4, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [4, 5] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                (by decide)
            · clear b5 c5 d5 f5
              obtain ⟨x0, e0, b0, c0, d0, f0⟩ := E 0 (by decide) 1 7 (by decide) (by decide)
              rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 5 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 8, 0, 5, 0, 7, 0, 1, 3, 0].getD v 0) (fun v => [2, 0, 9, 0, 6, 0, 0, 0, 0, 4].getD v 0) [1, 3, 5, 7, 8] [0, 2, 4, 6, 9] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [3, 0, 0, 4, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [0, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [4, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [5, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 2, 3, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [6, 0, 0, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 2, 3, 5, 7] [0, 4, 6] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [8, 0, 0, 4, 5, 0, 0, 0, 3, 0].getD v 0) [1, 2, 6, 9] [0, 3, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 2, 3, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [9, 0, 0, 0, 6, 0, 0, 0, 0, 4].getD v 0) [1, 2, 3, 5, 7] [0, 4, 6, 9] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
            · clear b5 c5 d5 f5
              exact key M (fun v => [0, 8, 0, 5, 0, 8, 0, 0, 3, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 6, 0, 0].getD v 0) [1, 3, 5, 8] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b5 c5 d5 f5
              exact key M (fun v => [0, 2, 3, 5, 0, 9, 0, 0, 0, 3].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 6, 0, 0].getD v 0) [1, 2, 3, 5, 9] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
          · clear b7 c7 d7 f7
            exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [7, 0, 0, 4, 5, 0, 0, 8, 3, 0].getD v 0) [1, 2, 6, 9] [0, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b7 c7 d7 f7
            obtain ⟨x2, e2, b2, c2, d2, f2⟩ := E 2 (by decide) 3 9 (by decide) (by decide)
            rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 4 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · clear b2 c2 d2 f2
              exact key M (fun v => [1, 2, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [0, 1, 2] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 1, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [1, 2] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              obtain ⟨x5, e5, b5, c5, d5, f5⟩ := E 5 (by decide) 0 6 (by decide) (by decide)
              rcases (show x5 = 1 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 3, 5, 0, 1, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 9, 0, 4].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 9, 0, 4].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [0, 0, 0, 4, 5, 3, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [0, 0, 0, 0, 5, 4, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                obtain ⟨x0, e0, b0, c0, d0, f0⟩ := E 0 (by decide) 1 7 (by decide) (by decide)
                rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 5 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 8, 0, 5, 0, 7, 0, 1, 3, 0].getD v 0) (fun v => [2, 0, 4, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 3, 5, 7, 8] [0, 2, 4, 6] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [3, 0, 0, 4, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [0, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [4, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [5, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 3, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [6, 0, 0, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 2, 3, 5, 7] [0, 4, 6] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [8, 0, 0, 4, 5, 0, 0, 0, 3, 0].getD v 0) [1, 2, 6, 9] [0, 3, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 3, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [9, 0, 0, 0, 6, 0, 0, 0, 0, 4].getD v 0) [1, 2, 3, 5, 7] [0, 4, 6, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [0, 0, 0, 4, 5, 8, 0, 0, 3, 0].getD v 0) [1, 2, 6, 9] [3, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 8, 0, 5, 0, 9, 0, 0, 3, 3].getD v 0) (fun v => [7, 0, 4, 0, 6, 0, 0, 2, 0, 0].getD v 0) [1, 3, 5, 8, 9] [0, 2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [1, 2, 5, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [0, 1, 2, 5] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 9, 0, 4].getD v 0) [1, 2, 6] [0, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 7, 0, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [1, 2, 7] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 9, 0, 4].getD v 0) [1, 2, 8] [0, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
        · clear b9 c9 d9 f9
          exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 1, 0, 7].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [1, 2, 7, 9] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b9 c9 d9 f9
          obtain ⟨x7, e7, b7, c7, d7, f7⟩ := E 7 (by decide) 1 2 (by decide) (by decide)
          rcases (show x7 = 0 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · clear b7 c7 d7 f7
            exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b7 c7 d7 f7
            exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [7, 0, 0, 4, 5, 0, 0, 3, 0, 0].getD v 0) [1, 2, 8, 9] [0, 3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b7 c7 d7 f7
            exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 4, 0, 0].getD v 0) [1, 2, 8, 9] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b7 c7 d7 f7
            exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 5, 0, 0].getD v 0) [1, 2, 8, 9] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b7 c7 d7 f7
            exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 6, 0, 0].getD v 0) [1, 2, 8, 9] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b7 c7 d7 f7
            obtain ⟨x2, e2, b2, c2, d2, f2⟩ := E 2 (by decide) 3 9 (by decide) (by decide)
            rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 4 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · clear b2 c2 d2 f2
              exact key M (fun v => [1, 2, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [0, 1, 2] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 1, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [1, 2] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              obtain ⟨x5, e5, b5, c5, d5, f5⟩ := E 5 (by decide) 0 6 (by decide) (by decide)
              rcases (show x5 = 1 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 8, 0, 5, 0, 1, 0, 0, 3, 0].getD v 0) (fun v => [7, 0, 4, 0, 6, 0, 0, 2, 0, 0].getD v 0) [1, 3, 5, 8] [0, 2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                obtain ⟨x3, e3, b3, c3, d3, f3⟩ := E 3 (by decide) 4 5 (by decide) (by decide)
                rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · clear b3 c3 d3 f3
                  exact key M (fun v => [1, 8, 0, 0, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [0, 1, 3, 8] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b3 c3 d3 f3
                  exact key M (fun v => [0, 8, 0, 1, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [1, 3, 8] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b3 c3 d3 f3
                  obtain ⟨x8, e8, b8, c8, d8, f8⟩ := E 8 (by decide) 2 3 (by decide) (by decide)
                  rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [1, 8, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [0, 1, 8] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 1, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [1, 8] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 0, 4, 0].getD v 0) [1, 2, 3] [4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 8, 0, 5, 0].getD v 0) [1, 2, 3] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 0, 6, 0].getD v 0) [1, 2, 3] [4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 1, 7, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [1, 7, 8] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 9, 8].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [1, 8, 9] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                · clear b3 c3 d3 f3
                  exact key M (fun v => [0, 8, 0, 6, 0, 0, 1, 0, 3, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [1, 3, 6, 8] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b3 c3 d3 f3
                  exact key M (fun v => [0, 8, 0, 7, 0, 0, 0, 1, 3, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [1, 3, 7, 8] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b3 c3 d3 f3
                  exact key M (fun v => [0, 8, 0, 8, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [1, 3, 8] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b3 c3 d3 f3
                  exact key M (fun v => [0, 8, 0, 9, 0, 0, 0, 0, 3, 3].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [1, 3, 8, 9] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [0, 0, 0, 4, 5, 3, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [0, 0, 0, 0, 5, 4, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                obtain ⟨x0, e0, b0, c0, d0, f0⟩ := E 0 (by decide) 1 7 (by decide) (by decide)
                rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 5 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 8, 0, 5, 0, 7, 0, 1, 3, 0].getD v 0) (fun v => [2, 0, 4, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 3, 5, 7, 8] [0, 2, 4, 6] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [3, 0, 0, 4, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [0, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [4, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [5, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [6, 0, 0, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [0, 4, 6] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  obtain ⟨x8, e8, b8, c8, d8, f8⟩ := E 8 (by decide) 2 3 (by decide) (by decide)
                  rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [1, 8, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [0, 1, 8] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 1, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [1, 8] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [1, 2, 3, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 0, 4, 0].getD v 0) [0, 1, 2, 3, 5] [4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    obtain ⟨x3, e3, b3, c3, d3, f3⟩ := E 3 (by decide) 4 5 (by decide) (by decide)
                    rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [1, 2, 3, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 8, 0, 5, 0].getD v 0) [0, 1, 2, 3] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 1, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 6, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3, 6] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 7, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3, 7] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 8, 0, 8, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [1, 3, 8] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 9, 0, 0, 0, 0, 0, 3].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3, 9] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 8, 0, 0, 0, 0, 1, 0, 6, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [1, 6, 8] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [1, 2, 3, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 8, 7, 0].getD v 0) [0, 1, 2, 3, 5] [4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 9, 8].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [1, 8, 9] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 3, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [9, 0, 0, 0, 6, 0, 0, 0, 0, 4].getD v 0) [1, 2, 3, 5, 7] [0, 4, 6, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 8, 0, 5, 0, 8, 0, 0, 3, 0].getD v 0) (fun v => [7, 0, 4, 0, 6, 0, 0, 2, 0, 0].getD v 0) [1, 3, 5, 8] [0, 2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 8, 0, 5, 0, 9, 0, 0, 3, 3].getD v 0) (fun v => [7, 0, 4, 0, 6, 0, 0, 2, 0, 0].getD v 0) [1, 3, 5, 8, 9] [0, 2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [1, 2, 5, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [0, 1, 2, 5] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 4, 5, 0, 0, 8, 3, 0].getD v 0) [1, 2, 6] [0, 3, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 7, 0, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [1, 2, 7] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              obtain ⟨x0, e0, b0, c0, d0, f0⟩ := E 0 (by decide) 1 7 (by decide) (by decide)
              rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 5 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · clear b0 c0 d0 f0
                obtain ⟨x5, e5, b5, c5, d5, f5⟩ := E 5 (by decide) 0 6 (by decide) (by decide)
                rcases (show x5 = 1 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 8, 0, 5, 0, 1, 0, 0, 3, 0].getD v 0) (fun v => [2, 0, 9, 0, 6, 0, 0, 0, 0, 4].getD v 0) [1, 3, 5, 8] [0, 2, 4, 6, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  obtain ⟨x8, e8, b8, c8, d8, f8⟩ := E 8 (by decide) 2 3 (by decide) (by decide)
                  rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [1, 8, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 3, 4, 5, 2, 0, 0, 0, 0].getD v 0) [0, 1, 8] [2, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 1, 0].getD v 0) (fun v => [0, 0, 3, 4, 5, 2, 0, 0, 0, 0].getD v 0) [1, 8] [2, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 0, 4, 0].getD v 0) [1, 2, 3, 5] [4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    obtain ⟨x3, e3, b3, c3, d3, f3⟩ := E 3 (by decide) 4 5 (by decide) (by decide)
                    rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [1, 2, 3, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 8, 0, 5, 0].getD v 0) [0, 1, 2, 3] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 1, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 8, 0, 5, 0].getD v 0) [1, 2, 3] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 8, 0, 5, 0].getD v 0) [1, 2, 3] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 8, 0, 6, 0, 0, 1, 0, 3, 0].getD v 0) (fun v => [0, 0, 9, 0, 5, 2, 0, 0, 0, 4].getD v 0) [1, 3, 6, 8] [2, 4, 5, 9] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 7, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 8, 0, 5, 0].getD v 0) [1, 2, 3, 7] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 8, 0, 8, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 9, 0, 5, 2, 0, 0, 0, 4].getD v 0) [1, 3, 8] [2, 4, 5, 9] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 9, 0, 0, 0, 0, 0, 3].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 8, 0, 5, 0].getD v 0) [1, 2, 3, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 0, 6, 0].getD v 0) [1, 2, 3, 5] [4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 1, 7, 0].getD v 0) (fun v => [0, 0, 3, 4, 5, 2, 0, 0, 0, 0].getD v 0) [1, 7, 8] [2, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 9, 8].getD v 0) (fun v => [0, 0, 3, 4, 5, 2, 0, 0, 0, 0].getD v 0) [1, 8, 9] [2, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [0, 0, 0, 4, 5, 3, 0, 0, 0, 0].getD v 0) [1, 2, 8] [3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 4, 0, 0, 0, 0].getD v 0) [1, 2, 8] [4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 8, 0, 5, 0, 7, 0, 1, 3, 0].getD v 0) (fun v => [2, 0, 9, 0, 6, 0, 0, 0, 0, 4].getD v 0) [1, 3, 5, 7, 8] [0, 2, 4, 6, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 8, 0, 5, 0, 8, 0, 0, 3, 0].getD v 0) (fun v => [2, 0, 9, 0, 6, 0, 0, 0, 0, 4].getD v 0) [1, 3, 5, 8] [0, 2, 4, 6, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 9, 0, 0, 0, 4].getD v 0) [1, 2, 8] [4, 5, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [3, 0, 0, 4, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8] [0, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [4, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [5, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [6, 0, 0, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8] [0, 4, 6] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b0 c0 d0 f0
                obtain ⟨x5, e5, b5, c5, d5, f5⟩ := E 5 (by decide) 0 6 (by decide) (by decide)
                rcases (show x5 = 1 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 8, 0, 5, 0, 1, 0, 0, 3, 0].getD v 0) (fun v => [7, 0, 9, 0, 6, 0, 0, 2, 0, 4].getD v 0) [1, 3, 5, 8] [0, 2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  obtain ⟨x8, e8, b8, c8, d8, f8⟩ := E 8 (by decide) 2 3 (by decide) (by decide)
                  rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [1, 8, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 3, 4, 5, 2, 0, 0, 0, 0].getD v 0) [0, 1, 8] [2, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 1, 0].getD v 0) (fun v => [0, 0, 3, 4, 5, 2, 0, 0, 0, 0].getD v 0) [1, 8] [2, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 0, 4, 0].getD v 0) [1, 2, 3, 5] [4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    obtain ⟨x3, e3, b3, c3, d3, f3⟩ := E 3 (by decide) 4 5 (by decide) (by decide)
                    rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [1, 2, 3, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 8, 0, 5, 0].getD v 0) [0, 1, 2, 3] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 1, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 6, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3, 6] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 7, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3, 7] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 8, 0, 8, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 9, 0, 5, 2, 0, 0, 0, 4].getD v 0) [1, 3, 8] [2, 4, 5, 9] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 9, 0, 0, 0, 0, 0, 3].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3, 9] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 0, 6, 0].getD v 0) [1, 2, 3, 5] [4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 1, 7, 0].getD v 0) (fun v => [0, 0, 3, 4, 5, 2, 0, 0, 0, 0].getD v 0) [1, 7, 8] [2, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 9, 8].getD v 0) (fun v => [0, 0, 3, 4, 5, 2, 0, 0, 0, 0].getD v 0) [1, 8, 9] [2, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [0, 0, 0, 4, 5, 3, 0, 0, 0, 0].getD v 0) [1, 2, 8] [3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 4, 0, 0, 0, 0].getD v 0) [1, 2, 8] [4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  obtain ⟨x8, e8, b8, c8, d8, f8⟩ := E 8 (by decide) 2 3 (by decide) (by decide)
                  rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [1, 8, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 3, 4, 5, 7, 0, 2, 0, 0].getD v 0) [0, 1, 8] [2, 3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 1, 0].getD v 0) (fun v => [0, 0, 3, 4, 5, 7, 0, 2, 0, 0].getD v 0) [1, 8] [2, 3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [1, 2, 3, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 0, 4, 0].getD v 0) [0, 1, 2, 3, 5] [4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    obtain ⟨x3, e3, b3, c3, d3, f3⟩ := E 3 (by decide) 4 5 (by decide) (by decide)
                    rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [1, 2, 3, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 8, 0, 5, 0].getD v 0) [0, 1, 2, 3] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 1, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 6, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3, 6] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 7, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3, 7] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 8, 0, 8, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 9, 0, 5, 7, 0, 2, 0, 4].getD v 0) [1, 3, 8] [2, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b3 c3 d3 f3
                      exact key M (fun v => [0, 2, 3, 9, 0, 0, 0, 0, 0, 3].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3, 9] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [1, 2, 3, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 0, 6, 0].getD v 0) [0, 1, 2, 3, 5] [4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [1, 2, 3, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 8, 7, 0].getD v 0) [0, 1, 2, 3, 5] [4, 6, 7, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 9, 8].getD v 0) (fun v => [0, 0, 3, 4, 5, 7, 0, 2, 0, 0].getD v 0) [1, 8, 9] [2, 3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 8, 0, 5, 0, 8, 0, 0, 3, 0].getD v 0) (fun v => [7, 0, 9, 0, 6, 0, 0, 2, 0, 4].getD v 0) [1, 3, 5, 8] [0, 2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b5 c5 d5 f5
                  exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 9, 0, 0, 0, 4].getD v 0) [1, 2, 8] [4, 5, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [9, 0, 0, 0, 5, 0, 0, 0, 0, 4].getD v 0) [1, 2, 8] [0, 4, 5, 9] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
          · clear b7 c7 d7 f7
            obtain ⟨x2, e2, b2, c2, d2, f2⟩ := E 2 (by decide) 3 9 (by decide) (by decide)
            rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 4 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · clear b2 c2 d2 f2
              exact key M (fun v => [1, 2, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [0, 1, 2] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 1, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [1, 2] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              obtain ⟨x5, e5, b5, c5, d5, f5⟩ := E 5 (by decide) 0 6 (by decide) (by decide)
              rcases (show x5 = 1 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 3, 5, 0, 1, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 9, 0, 4].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 3, 5, 0, 2, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 9, 0, 4].getD v 0) [1, 2, 3, 5] [0, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [0, 0, 0, 4, 5, 3, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [0, 0, 0, 0, 5, 4, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                obtain ⟨x0, e0, b0, c0, d0, f0⟩ := E 0 (by decide) 1 7 (by decide) (by decide)
                rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 5 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 8, 0, 5, 0, 7, 0, 1, 3, 0].getD v 0) (fun v => [2, 0, 4, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 3, 5, 7, 8] [0, 2, 4, 6] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [3, 0, 0, 4, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [0, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [4, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [5, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [6, 0, 0, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [0, 4, 6] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b0 c0 d0 f0
                  obtain ⟨x3, e3, b3, c3, d3, f3⟩ := E 3 (by decide) 4 5 (by decide) (by decide)
                  rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · clear b3 c3 d3 f3
                    exact key M (fun v => [1, 2, 3, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 7, 0, 9, 0, 4].getD v 0) [0, 1, 2, 3] [4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b3 c3 d3 f3
                    exact key M (fun v => [0, 2, 3, 1, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 7, 0, 9, 0, 4].getD v 0) [1, 2, 3] [4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b3 c3 d3 f3
                    exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 7, 0, 9, 0, 4].getD v 0) [1, 2, 3] [4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b3 c3 d3 f3
                    exact key M (fun v => [0, 2, 3, 6, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 7, 0, 9, 0, 4].getD v 0) [1, 2, 3, 6] [4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b3 c3 d3 f3
                    obtain ⟨x8, e8, b8, c8, d8, f8⟩ := E 8 (by decide) 2 3 (by decide) (by decide)
                    rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · clear b8 c8 d8 f8
                      exact key M (fun v => [1, 8, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [0, 1, 8] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b8 c8 d8 f8
                      exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 1, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [1, 8] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b8 c8 d8 f8
                      exact key M (fun v => [0, 2, 3, 7, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 0, 4, 0].getD v 0) [1, 2, 3, 7] [4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b8 c8 d8 f8
                      exact key M (fun v => [0, 2, 3, 7, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3, 7] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b8 c8 d8 f8
                      exact key M (fun v => [0, 2, 3, 7, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 0, 6, 0].getD v 0) [1, 2, 3, 7] [4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b8 c8 d8 f8
                      exact key M (fun v => [1, 2, 3, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 9, 7, 4].getD v 0) [0, 1, 2, 3, 5] [4, 6, 7, 8, 9] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b8 c8 d8 f8
                      exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 9, 8].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [1, 8, 9] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                  · clear b3 c3 d3 f3
                    exact key M (fun v => [0, 8, 0, 8, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [1, 3, 8] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b3 c3 d3 f3
                    exact key M (fun v => [0, 8, 0, 9, 0, 0, 0, 0, 3, 3].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [1, 3, 8, 9] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                · clear b0 c0 d0 f0
                  exact key M (fun v => [0, 2, 3, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [9, 0, 0, 0, 6, 0, 0, 0, 0, 4].getD v 0) [1, 2, 3, 5, 7] [0, 4, 6, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 8, 0, 5, 0, 8, 0, 0, 3, 0].getD v 0) (fun v => [7, 0, 4, 0, 6, 0, 0, 2, 0, 0].getD v 0) [1, 3, 5, 8] [0, 2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b5 c5 d5 f5
                exact key M (fun v => [0, 8, 0, 5, 0, 9, 0, 0, 3, 3].getD v 0) (fun v => [7, 0, 4, 0, 6, 0, 0, 2, 0, 0].getD v 0) [1, 3, 5, 8, 9] [0, 2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [1, 2, 5, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [0, 1, 2, 5] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 9, 0, 4].getD v 0) [1, 2, 6] [0, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 7, 0, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [1, 2, 7] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b2 c2 d2 f2
              exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 9, 0, 4].getD v 0) [1, 2, 8] [0, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
      · clear b1 c1 d1 f1
        exact key M (fun v => [1, 5, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [0, 1, 5] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b1 c1 d1 f1
        exact key M (fun v => [0, 6, 0, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 3, 4, 5, 0, 0, 2, 0, 0].getD v 0) [1, 6] [0, 2, 3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b1 c1 d1 f1
        exact key M (fun v => [0, 7, 0, 0, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [1, 7] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b1 c1 d1 f1
        obtain ⟨x2, e2, b2, c2, d2, f2⟩ := E 2 (by decide) 3 9 (by decide) (by decide)
        rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 4 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · clear b2 c2 d2 f2
          exact key M (fun v => [1, 2, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [0, 1, 2] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b2 c2 d2 f2
          exact key M (fun v => [0, 2, 1, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [1, 2] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b2 c2 d2 f2
          exact key M (fun v => [1, 9, 0, 5, 0, 0, 0, 0, 0, 3].getD v 0) (fun v => [0, 0, 4, 0, 6, 0, 8, 0, 2, 0].getD v 0) [0, 1, 3, 5, 9] [2, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b2 c2 d2 f2
          exact key M (fun v => [1, 2, 5, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [0, 1, 2, 5] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b2 c2 d2 f2
          exact key M (fun v => [1, 9, 0, 5, 0, 0, 0, 0, 0, 3].getD v 0) (fun v => [0, 0, 6, 0, 6, 0, 8, 0, 2, 0].getD v 0) [0, 1, 3, 5, 9] [2, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b2 c2 d2 f2
          exact key M (fun v => [0, 2, 7, 0, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 8, 0, 3, 0].getD v 0) [1, 2, 7] [3, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b2 c2 d2 f2
          exact key M (fun v => [1, 9, 0, 5, 0, 0, 0, 0, 0, 3].getD v 0) (fun v => [0, 0, 8, 0, 6, 0, 8, 0, 2, 0].getD v 0) [0, 1, 3, 5, 9] [2, 4, 6, 8] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (by decide)
    · clear b6 c6 d6 f6
      exact key M (fun v => [1, 2, 3, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 9, 0, 0, 4].getD v 0) [0, 1, 2, 3, 5] [4, 6, 9] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
        (by decide)
  · clear b4 c4 d4 f4
    exact key M (fun v => [1, 8, 0, 5, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 9, 0, 2, 0, 0, 0, 0, 4].getD v 0) [0, 1, 3, 5, 8] [2, 4, 9] (by decide) (by decide) (by decide) (by decide)
      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
      (by decide)
  · clear b4 c4 d4 f4
    obtain ⟨x9, e9, b9, c9, d9, f9⟩ := E 9 (by decide) 3 4 (by decide) (by decide)
    rcases (show x9 = 0 ∨ x9 = 1 ∨ x9 = 2 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · clear b9 c9 d9 f9
      exact key M (fun v => [1, 2, 9, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 3, 0, 0, 0, 0, 0].getD v 0) [0, 1, 2, 9] [3, 4] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
        (by decide)
    · clear b9 c9 d9 f9
      exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 0, 1].getD v 0) (fun v => [0, 0, 0, 4, 3, 0, 0, 0, 0, 0].getD v 0) [1, 2, 9] [3, 4] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
        (by decide)
    · clear b9 c9 d9 f9
      exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 0, 2].getD v 0) (fun v => [0, 0, 0, 4, 3, 0, 0, 0, 0, 0].getD v 0) [1, 2, 9] [3, 4] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
        (by decide)
    · clear b9 c9 d9 f9
      exact key M (fun v => [1, 2, 9, 0, 0, 0, 0, 0, 0, 5].getD v 0) (fun v => [0, 0, 0, 4, 3, 0, 0, 0, 0, 0].getD v 0) [0, 1, 2, 5, 9] [3, 4] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
        (by decide)
    · clear b9 c9 d9 f9
      exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [0, 0, 0, 4, 3, 0, 0, 0, 0, 0].getD v 0) [1, 2, 6, 9] [3, 4] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
        (by decide)
    · clear b9 c9 d9 f9
      exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 1, 0, 7].getD v 0) (fun v => [0, 0, 0, 4, 3, 0, 0, 0, 0, 0].getD v 0) [1, 2, 7, 9] [3, 4] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
        (by decide)
    · clear b9 c9 d9 f9
      exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [0, 0, 0, 4, 3, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [3, 4] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
        (by decide)
  · clear b4 c4 d4 f4
    exact key M (fun v => [1, 8, 0, 5, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 9, 0, 7, 0, 0, 2, 0, 4].getD v 0) [0, 1, 3, 5, 8] [2, 4, 7, 9] (by decide) (by decide) (by decide) (by decide)
      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
      (by decide)
  · clear b4 c4 d4 f4
    obtain ⟨x9, e9, b9, c9, d9, f9⟩ := E 9 (by decide) 3 4 (by decide) (by decide)
    rcases (show x9 = 0 ∨ x9 = 1 ∨ x9 = 2 ∨ x9 = 5 ∨ x9 = 6 ∨ x9 = 7 ∨ x9 = 8 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · clear b9 c9 d9 f9
      exact key M (fun v => [1, 2, 9, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [0, 1, 2, 9] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
        (by decide)
    · clear b9 c9 d9 f9
      exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 0, 1].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [1, 2, 9] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
        (by decide)
    · clear b9 c9 d9 f9
      exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 0, 2].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [1, 2, 9] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
        (by decide)
    · clear b9 c9 d9 f9
      exact key M (fun v => [1, 2, 9, 0, 0, 0, 0, 0, 0, 5].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [0, 1, 2, 5, 9] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
        (by decide)
    · clear b9 c9 d9 f9
      exact key M (fun v => [0, 2, 9, 0, 0, 0, 1, 0, 0, 6].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [1, 2, 6, 9] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
        (by decide)
    · clear b9 c9 d9 f9
      exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 1, 0, 7].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [1, 2, 7, 9] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
        (by decide)
    · clear b9 c9 d9 f9
      obtain ⟨x6, e6, b6, c6, d6, f6⟩ := E 6 (by decide) 0 1 (by decide) (by decide)
      rcases (show x6 = 2 ∨ x6 = 3 ∨ x6 = 4 ∨ x6 = 5 ∨ x6 = 7 ∨ x6 = 8 ∨ x6 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · clear b6 c6 d6 f6
        exact key M (fun v => [1, 8, 0, 5, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 9, 0, 6, 0, 2, 0, 0, 4].getD v 0) [0, 1, 3, 5, 8] [2, 4, 6, 9] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b6 c6 d6 f6
        exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [0, 0, 0, 4, 6, 0, 3, 0, 0, 0].getD v 0) [1, 2, 8, 9] [3, 4, 6] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b6 c6 d6 f6
        exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 4, 0, 0, 0].getD v 0) [1, 2, 8, 9] [4, 6] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
          (by decide)
      · clear b6 c6 d6 f6
        exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 5, 0, 0, 0].getD v 0) [1, 2, 8, 9] [4, 5, 6] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b6 c6 d6 f6
        exact key M (fun v => [1, 8, 0, 5, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 9, 0, 6, 0, 7, 2, 0, 4].getD v 0) [0, 1, 3, 5, 8] [2, 4, 6, 7, 9] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by decide)
      · clear b6 c6 d6 f6
        obtain ⟨x1, e1, b1, c1, d1, f1⟩ := E 1 (by decide) 2 8 (by decide) (by decide)
        rcases (show x1 = 0 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 7 ∨ x1 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · clear b1 c1 d1 f1
          exact key M (fun v => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [0, 1] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b1 c1 d1 f1
          exact key M (fun v => [1, 3, 0, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 9, 0, 8, 0, 0, 0, 2, 4].getD v 0) [0, 1, 3, 5] [2, 4, 8, 9] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b1 c1 d1 f1
          obtain ⟨x2, e2, b2, c2, d2, f2⟩ := E 2 (by decide) 3 9 (by decide) (by decide)
          rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 4 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · clear b2 c2 d2 f2
            exact key M (fun v => [1, 2, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [0, 1, 2] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b2 c2 d2 f2
            exact key M (fun v => [0, 2, 1, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [1, 2] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b2 c2 d2 f2
            obtain ⟨x5, e5, b5, c5, d5, f5⟩ := E 5 (by decide) 0 6 (by decide) (by decide)
            rcases (show x5 = 1 ∨ x5 = 2 ∨ x5 = 3 ∨ x5 = 4 ∨ x5 = 7 ∨ x5 = 8 ∨ x5 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · clear b5 c5 d5 f5
              exact key M (fun v => [0, 8, 0, 5, 0, 1, 0, 0, 3, 0].getD v 0) (fun v => [7, 0, 4, 0, 6, 0, 0, 2, 0, 0].getD v 0) [1, 3, 5, 8] [0, 2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b5 c5 d5 f5
              obtain ⟨x3, e3, b3, c3, d3, f3⟩ := E 3 (by decide) 4 5 (by decide) (by decide)
              rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · clear b3 c3 d3 f3
                exact key M (fun v => [1, 8, 0, 0, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [0, 1, 3, 8] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b3 c3 d3 f3
                exact key M (fun v => [0, 8, 0, 1, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [1, 3, 8] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b3 c3 d3 f3
                obtain ⟨x8, e8, b8, c8, d8, f8⟩ := E 8 (by decide) 2 3 (by decide) (by decide)
                rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · clear b8 c8 d8 f8
                  exact key M (fun v => [1, 8, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [0, 1, 8] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b8 c8 d8 f8
                  exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 1, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [1, 8] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b8 c8 d8 f8
                  exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 8, 0, 0, 0, 4, 0].getD v 0) [1, 2, 3] [4, 8] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                    (by decide)
                · clear b8 c8 d8 f8
                  exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 8, 0, 5, 0].getD v 0) [1, 2, 3] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b8 c8 d8 f8
                  exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 0, 6, 0].getD v 0) [1, 2, 3] [4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b8 c8 d8 f8
                  exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 1, 7, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [1, 7, 8] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b8 c8 d8 f8
                  exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 8, 0, 0, 0, 9, 4].getD v 0) [1, 2, 3] [4, 8, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (by decide)
              · clear b3 c3 d3 f3
                exact key M (fun v => [0, 8, 0, 6, 0, 0, 1, 0, 3, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [1, 3, 6, 8] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b3 c3 d3 f3
                exact key M (fun v => [0, 8, 0, 7, 0, 0, 0, 1, 3, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [1, 3, 7, 8] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b3 c3 d3 f3
                exact key M (fun v => [0, 8, 0, 8, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [1, 3, 8] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b3 c3 d3 f3
                exact key M (fun v => [0, 8, 0, 9, 0, 0, 0, 0, 3, 3].getD v 0) (fun v => [0, 0, 4, 0, 5, 2, 0, 0, 0, 0].getD v 0) [1, 3, 8, 9] [2, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
            · clear b5 c5 d5 f5
              exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [0, 0, 0, 4, 5, 3, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b5 c5 d5 f5
              exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [0, 0, 0, 0, 5, 4, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [4, 5] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                (by decide)
            · clear b5 c5 d5 f5
              obtain ⟨x0, e0, b0, c0, d0, f0⟩ := E 0 (by decide) 1 7 (by decide) (by decide)
              rcases (show x0 = 2 ∨ x0 = 3 ∨ x0 = 4 ∨ x0 = 5 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 8, 0, 5, 0, 7, 0, 1, 3, 0].getD v 0) (fun v => [2, 0, 4, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 3, 5, 7, 8] [0, 2, 4, 6] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [3, 0, 0, 4, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [0, 3, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [4, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [5, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [0, 4, 5] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [6, 0, 0, 0, 6, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [0, 4, 6] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b0 c0 d0 f0
                obtain ⟨x3, e3, b3, c3, d3, f3⟩ := E 3 (by decide) 4 5 (by decide) (by decide)
                rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · clear b3 c3 d3 f3
                  exact key M (fun v => [1, 8, 0, 0, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [0, 1, 3, 8] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b3 c3 d3 f3
                  exact key M (fun v => [0, 8, 0, 1, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [1, 3, 8] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b3 c3 d3 f3
                  obtain ⟨x7, e7, b7, c7, d7, f7⟩ := E 7 (by decide) 1 2 (by decide) (by decide)
                  rcases (show x7 = 0 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · clear b7 c7 d7 f7
                    exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 3] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b7 c7 d7 f7
                    exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [0, 0, 0, 4, 5, 7, 0, 3, 0, 0].getD v 0) [1, 2, 8, 9] [3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b7 c7 d7 f7
                    exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 7, 0, 4, 0, 0].getD v 0) [1, 2, 3] [4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b7 c7 d7 f7
                    exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 7, 0, 5, 0, 0].getD v 0) [1, 2, 3] [4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b7 c7 d7 f7
                    exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 6, 0, 0].getD v 0) [1, 2, 3] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b7 c7 d7 f7
                    obtain ⟨x8, e8, b8, c8, d8, f8⟩ := E 8 (by decide) 2 3 (by decide) (by decide)
                    rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · clear b8 c8 d8 f8
                      exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 8, 0, 0, 0, 0, 0].getD v 0) [1, 2, 3] [0, 4, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b8 c8 d8 f8
                      exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 1, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [1, 8] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b8 c8 d8 f8
                      exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 8, 0, 0, 0, 4, 0].getD v 0) [1, 2, 3] [4, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                        (by decide)
                    · clear b8 c8 d8 f8
                      exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b8 c8 d8 f8
                      exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 0, 6, 0].getD v 0) [1, 2, 3] [4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b8 c8 d8 f8
                      exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 8, 0, 0, 8, 7, 0].getD v 0) [1, 2, 3] [4, 7, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b8 c8 d8 f8
                      exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 8, 0, 0, 0, 9, 4].getD v 0) [1, 2, 3] [4, 8, 9] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (by decide)
                  · clear b7 c7 d7 f7
                    exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 7, 0, 9, 0, 4].getD v 0) [1, 2, 3] [4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                · clear b3 c3 d3 f3
                  exact key M (fun v => [0, 8, 0, 6, 0, 0, 1, 0, 3, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [1, 3, 6, 8] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b3 c3 d3 f3
                  obtain ⟨x8, e8, b8, c8, d8, f8⟩ := E 8 (by decide) 2 3 (by decide) (by decide)
                  rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 2, 3, 7, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 8, 0, 0, 0, 0, 0].getD v 0) [1, 2, 3, 7] [0, 4, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 1, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [1, 8] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 2, 3, 7, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 8, 0, 0, 0, 4, 0].getD v 0) [1, 2, 3, 7] [4, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 2, 3, 7, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [8, 0, 0, 0, 5, 0, 0, 0, 5, 0].getD v 0) [1, 2, 3, 7] [0, 4, 5, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 2, 3, 7, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 0, 6, 0].getD v 0) [1, 2, 3, 7] [4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                  · clear b8 c8 d8 f8
                    obtain ⟨x7, e7, b7, c7, d7, f7⟩ := E 7 (by decide) 1 2 (by decide) (by decide)
                    rcases (show x7 = 0 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · clear b7 c7 d7 f7
                      exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8, 9] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b7 c7 d7 f7
                      exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [0, 0, 0, 4, 5, 7, 0, 3, 0, 0].getD v 0) [1, 2, 8, 9] [3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b7 c7 d7 f7
                      exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [0, 0, 0, 0, 5, 7, 0, 4, 0, 0].getD v 0) [1, 2, 8, 9] [4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b7 c7 d7 f7
                      exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [0, 0, 0, 0, 5, 7, 0, 5, 0, 0].getD v 0) [1, 2, 8, 9] [4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b7 c7 d7 f7
                      exact key M (fun v => [0, 2, 9, 0, 0, 0, 0, 0, 2, 8].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 6, 0, 0].getD v 0) [1, 2, 8, 9] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b7 c7 d7 f7
                      exact key M (fun v => [1, 2, 3, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 8, 0, 0, 8, 7, 0].getD v 0) [0, 1, 2, 3, 5] [4, 7, 8] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                        (by decide)
                    · clear b7 c7 d7 f7
                      exact key M (fun v => [1, 2, 3, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 8, 0, 0, 9, 7, 4].getD v 0) [0, 1, 2, 3, 5] [4, 7, 8, 9] (by decide) (by decide) (by decide) (by decide)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                        (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                        (by decide)
                  · clear b8 c8 d8 f8
                    exact key M (fun v => [0, 2, 3, 7, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 8, 0, 0, 0, 9, 4].getD v 0) [1, 2, 3, 7] [4, 8, 9] (by decide) (by decide) (by decide) (by decide)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                      (by decide)
                · clear b3 c3 d3 f3
                  exact key M (fun v => [0, 8, 0, 8, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [1, 3, 8] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b3 c3 d3 f3
                  exact key M (fun v => [0, 8, 0, 9, 0, 0, 0, 0, 3, 3].getD v 0) (fun v => [0, 0, 4, 0, 5, 7, 0, 2, 0, 0].getD v 0) [1, 3, 8, 9] [2, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
              · clear b0 c0 d0 f0
                exact key M (fun v => [0, 2, 3, 5, 0, 7, 0, 1, 0, 0].getD v 0) (fun v => [9, 0, 0, 0, 6, 0, 0, 0, 0, 4].getD v 0) [1, 2, 3, 5, 7] [0, 4, 6, 9] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
            · clear b5 c5 d5 f5
              exact key M (fun v => [0, 8, 0, 5, 0, 8, 0, 0, 3, 0].getD v 0) (fun v => [7, 0, 4, 0, 6, 0, 0, 2, 0, 0].getD v 0) [1, 3, 5, 8] [0, 2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b5 c5 d5 f5
              exact key M (fun v => [0, 8, 0, 5, 0, 9, 0, 0, 3, 3].getD v 0) (fun v => [7, 0, 4, 0, 6, 0, 0, 2, 0, 0].getD v 0) [1, 3, 5, 8, 9] [0, 2, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
          · clear b2 c2 d2 f2
            exact key M (fun v => [1, 2, 5, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [0, 1, 2, 5] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b2 c2 d2 f2
            exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [1, 2, 6] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b2 c2 d2 f2
            exact key M (fun v => [0, 2, 7, 0, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [1, 2, 7] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b2 c2 d2 f2
            obtain ⟨x7, e7, b7, c7, d7, f7⟩ := E 7 (by decide) 1 2 (by decide) (by decide)
            rcases (show x7 = 0 ∨ x7 = 3 ∨ x7 = 4 ∨ x7 = 5 ∨ x7 = 6 ∨ x7 = 8 ∨ x7 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · clear b7 c7 d7 f7
              exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 0, 0, 0].getD v 0) [1, 2, 8] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b7 c7 d7 f7
              exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [7, 0, 0, 4, 5, 0, 0, 3, 0, 0].getD v 0) [1, 2, 8] [0, 3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b7 c7 d7 f7
              exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 4, 0, 0].getD v 0) [1, 2, 8] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b7 c7 d7 f7
              exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 5, 0, 0].getD v 0) [1, 2, 8] [0, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b7 c7 d7 f7
              exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [7, 0, 0, 0, 6, 0, 0, 6, 0, 0].getD v 0) [1, 2, 8] [0, 4, 6, 7] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
            · clear b7 c7 d7 f7
              obtain ⟨x8, e8, b8, c8, d8, f8⟩ := E 8 (by decide) 2 3 (by decide) (by decide)
              rcases (show x8 = 0 ∨ x8 = 1 ∨ x8 = 4 ∨ x8 = 5 ∨ x8 = 6 ∨ x8 = 7 ∨ x8 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · clear b8 c8 d8 f8
                exact key M (fun v => [0, 2, 3, 5, 0, 6, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 8, 0, 0, 8, 0, 0].getD v 0) [1, 2, 3, 5, 6] [0, 4, 7, 8] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b8 c8 d8 f8
                exact key M (fun v => [0, 8, 0, 0, 0, 0, 0, 0, 1, 0].getD v 0) (fun v => [7, 0, 3, 4, 5, 0, 0, 2, 0, 0].getD v 0) [1, 8] [0, 2, 3, 4, 5, 7] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b8 c8 d8 f8
                exact key M (fun v => [1, 2, 3, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 8, 0, 0, 0, 4, 0].getD v 0) [0, 1, 2, 3, 5] [4, 8] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
                  (by decide)
              · clear b8 c8 d8 f8
                obtain ⟨x3, e3, b3, c3, d3, f3⟩ := E 3 (by decide) 4 5 (by decide) (by decide)
                rcases (show x3 = 0 ∨ x3 = 1 ∨ x3 = 2 ∨ x3 = 6 ∨ x3 = 7 ∨ x3 = 8 ∨ x3 = 9 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · clear b3 c3 d3 f3
                  exact key M (fun v => [1, 2, 3, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 8, 0, 5, 0].getD v 0) [0, 1, 2, 3] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b3 c3 d3 f3
                  exact key M (fun v => [0, 2, 3, 1, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 8, 0, 5, 0].getD v 0) [1, 2, 3] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b3 c3 d3 f3
                  exact key M (fun v => [0, 2, 3, 2, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 8, 0, 5, 0].getD v 0) [1, 2, 3] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b3 c3 d3 f3
                  exact key M (fun v => [0, 2, 3, 6, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 8, 5, 0].getD v 0) [1, 2, 3, 6] [0, 4, 5, 7, 8] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b3 c3 d3 f3
                  exact key M (fun v => [0, 2, 3, 7, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 8, 0, 5, 0].getD v 0) [1, 2, 3, 7] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b3 c3 d3 f3
                  exact key M (fun v => [0, 8, 0, 8, 0, 0, 0, 0, 3, 0].getD v 0) (fun v => [7, 0, 9, 0, 5, 0, 0, 2, 0, 4].getD v 0) [1, 3, 8] [0, 2, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
                · clear b3 c3 d3 f3
                  exact key M (fun v => [0, 2, 3, 9, 0, 0, 0, 0, 0, 3].getD v 0) (fun v => [0, 0, 0, 0, 5, 6, 8, 0, 5, 0].getD v 0) [1, 2, 3, 9] [4, 5, 6, 8] (by decide) (by decide) (by decide) (by decide)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                    (by decide)
              · clear b8 c8 d8 f8
                exact key M (fun v => [1, 2, 3, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 8, 0, 6, 0].getD v 0) [0, 1, 2, 3, 5] [4, 6, 8] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b8 c8 d8 f8
                exact key M (fun v => [1, 2, 3, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 8, 0, 0, 8, 7, 0].getD v 0) [0, 1, 2, 3, 5] [4, 7, 8] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
              · clear b8 c8 d8 f8
                exact key M (fun v => [1, 2, 3, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 8, 0, 0, 0, 9, 4].getD v 0) [0, 1, 2, 3, 5] [4, 8, 9] (by decide) (by decide) (by decide) (by decide)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                  (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                  (by decide)
            · clear b7 c7 d7 f7
              exact key M (fun v => [0, 2, 8, 0, 0, 0, 0, 0, 2, 0].getD v 0) (fun v => [7, 0, 0, 0, 5, 0, 0, 9, 0, 4].getD v 0) [1, 2, 8] [0, 4, 5, 7, 9] (by decide) (by decide) (by decide) (by decide)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
                (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
                (by decide)
        · clear b1 c1 d1 f1
          exact key M (fun v => [1, 5, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [0, 1, 5] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b1 c1 d1 f1
          exact key M (fun v => [0, 6, 0, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [1, 6] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b1 c1 d1 f1
          exact key M (fun v => [0, 7, 0, 0, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [1, 7] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
            (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
            (by decide)
        · clear b1 c1 d1 f1
          obtain ⟨x2, e2, b2, c2, d2, f2⟩ := E 2 (by decide) 3 9 (by decide) (by decide)
          rcases (show x2 = 0 ∨ x2 = 1 ∨ x2 = 4 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 ∨ x2 = 8 from by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · clear b2 c2 d2 f2
            exact key M (fun v => [1, 2, 0, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [0, 1, 2] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b2 c2 d2 f2
            exact key M (fun v => [0, 2, 1, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [1, 2] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b2 c2 d2 f2
            exact key M (fun v => [1, 9, 0, 5, 0, 0, 0, 0, 0, 3].getD v 0) (fun v => [0, 0, 4, 0, 8, 0, 0, 0, 2, 0].getD v 0) [0, 1, 3, 5, 9] [2, 4, 8] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b2 c2 d2 f2
            exact key M (fun v => [1, 2, 5, 0, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [0, 1, 2, 5] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b2 c2 d2 f2
            exact key M (fun v => [0, 2, 6, 0, 0, 0, 1, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [1, 2, 6] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b2 c2 d2 f2
            exact key M (fun v => [0, 2, 7, 0, 0, 0, 0, 1, 0, 0].getD v 0) (fun v => [0, 0, 0, 4, 8, 0, 0, 0, 3, 0].getD v 0) [1, 2, 7] [3, 4, 8] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by decide)
          · clear b2 c2 d2 f2
            exact key M (fun v => [1, 9, 0, 5, 0, 0, 0, 0, 0, 3].getD v 0) (fun v => [0, 0, 8, 0, 8, 0, 0, 0, 2, 0].getD v 0) [0, 1, 3, 5, 9] [2, 4, 8] (by decide) (by decide) (by decide) (by decide)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
              (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
              (by decide)
      · clear b6 c6 d6 f6
        exact key M (fun v => [1, 2, 3, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 6, 0, 9, 0, 0, 4].getD v 0) [0, 1, 2, 3, 5] [4, 6, 9] (by decide) (by decide) (by decide) (by decide)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
          (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
          (by decide)
  · clear b4 c4 d4 f4
    exact key M (fun v => [1, 2, 3, 5, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 0, 0, 9, 0, 0, 0, 0, 4].getD v 0) [0, 1, 2, 3, 5] [4, 9] (by decide) (by decide) (by decide) (by decide)
      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (fun v hv => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
      (by decide)
