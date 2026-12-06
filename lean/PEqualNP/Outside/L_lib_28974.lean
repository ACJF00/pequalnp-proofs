import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28974_aux

def NN : List (List ℕ) := [[6, 8], [4, 5], [0, 7], [1, 9], [0, 2, 5], [0, 2], [3, 7, 8], [1, 3], [3, 7], [1, 2]]

def Gx (X : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  NN.getD v [] ++ (X.filter (fun p => p.1 == v)).map Prod.snd

def check (X : List (ℕ × ℕ)) (A B : List ℕ) : Bool :=
  A.contains 0 && B.contains 7 &&
  A.all (fun a => decide (a < 10) && !B.contains a && (Gx X a).any (fun b => A.contains b)) &&
  B.all (fun a => decide (a < 10) && (Gx X a).any (fun b => B.contains b))

theorem walk (M : List (List ℕ)) (S : List ℕ) (hS : ∀ a ∈ S, ∃ b ∈ S, b ∈ M.getD a [])
    (x : ℕ) (hx : x ∈ S) : ∃ p : ℕ → ℕ, p 0 = x ∧ ∀ i, p i ∈ S ∧ p (i + 1) ∈ M.getD (p i) [] := by
  classical
  let f : ℕ → ℕ := fun a => if h : ∃ b ∈ S, b ∈ M.getD a [] then Classical.choose h else a
  have hf : ∀ a ∈ S, f a ∈ S ∧ f a ∈ M.getD a [] := by
    intro a ha
    have h := hS a ha
    simp only [f, dif_pos h]
    exact Classical.choose_spec h
  have hinv : ∀ i, f^[i] x ∈ S := by
    intro i
    induction i with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).1
  refine ⟨fun i => f^[i] x, rfl, fun i => ⟨hinv i, ?_⟩⟩
  show f^[i + 1] x ∈ M.getD (f^[i] x) []
  rw [Function.iterate_succ_apply']
  exact (hf _ (hinv i)).2

theorem gmem (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (X : List (ℕ × ℕ)) (hX : ∀ p ∈ X, p.2 ∈ M.getD p.1 []) (a : ℕ) (ha : a < 10) (b : ℕ)
    (hb : b ∈ Gx X a) : b ∈ M.getD a [] := by
  unfold Gx at hb
  rcases List.mem_append.1 hb with h | h
  · exact hN a ha b h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    rcases List.mem_filter.1 hp with ⟨hp1, hp2⟩
    have : p.1 = a := by simpa using hp2
    rw [← this]; exact hX p hp1

theorem sound (M : List (List ℕ)) (hN : ∀ v, v < 10 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (X : List (ℕ × ℕ)) (A B : List ℕ) (hX : ∀ p ∈ X, p.2 ∈ M.getD p.1 [])
    (hc : check X A B = true) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.contains_iff,
    decide_eq_true_eq, Bool.not_eq_true', List.elem_eq_mem] at hc
  obtain ⟨⟨⟨h0, h7⟩, hA⟩, hB⟩ := hc
  have h0' : (0 : ℕ) ∈ A := by simpa using h0
  have h7' : (7 : ℕ) ∈ B := by simpa using h7
  have hA' : ∀ a ∈ A, a ∉ B ∧ ∃ b ∈ A, b ∈ M.getD a [] := by
    intro a ha
    obtain ⟨⟨hlt, hnb⟩, b, hb, hbA⟩ := hA a ha
    refine ⟨by simpa using hnb, b, by simpa using hbA, gmem M hN X hX a hlt b hb⟩
  have hB' : ∀ a ∈ B, ∃ b ∈ B, b ∈ M.getD a [] := by
    intro a ha
    obtain ⟨hlt, b, hb, hbB⟩ := hB a ha
    exact ⟨b, by simpa using hbB, gmem M hN X hX a hlt b hb⟩
  obtain ⟨p, hp0, hp⟩ := walk M A (fun a ha => (hA' a ha).2) 0 h0'
  obtain ⟨q, hq0, hq⟩ := walk M B hB' 7 h7'
  refine ⟨p, q, hp0, hq0, fun i => ⟨(hp i).2, (hq i).2⟩, fun i j h => ?_⟩
  exact (hA' _ (hp i).1).1 (h ▸ (hq j).1)

theorem extra (M : List (List ℕ)) (v a b : ℕ) (hc : 3 ≤ (M.getD v []).toFinset.card) :
    ∃ w ∈ M.getD v [], w ≠ a ∧ w ≠ b := by
  classical
  by_contra h
  push_neg at h
  have hsub : (M.getD v []).toFinset ⊆ {a, b} := by
    intro w hw
    rw [List.mem_toFinset] at hw
    have := h w hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hwa : w = a
    · exact Or.inl hwa
    · exact Or.inr (this hwa)
  have h1 := Finset.card_le_card hsub
  have h2 : ({a, b} : Finset ℕ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  omega

end PEqualNP.Outside.L_lib_28974_aux

open PEqualNP.Outside.L_lib_28974_aux in
theorem PEqualNP.Outside.L_lib_28974 : let N : List (List ℕ) := [[6, 8], [4, 5], [0, 7], [1, 9], [0, 2, 5], [0, 2], [3, 7, 8], [1, 3], [3, 7], [1, 2]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ hM
  have hN : ∀ v, v < 10 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  obtain ⟨e3, h3, h3a, h3b⟩ := extra M 3 1 9 (hM 3 (by norm_num)).2.2
  obtain ⟨e7, h7, h7a, h7b⟩ := extra M 7 1 3 (hM 7 (by norm_num)).2.2
  obtain ⟨e8, h8, h8a, h8b⟩ := extra M 8 3 7 (hM 8 (by norm_num)).2.2
  obtain ⟨e9, h9, h9a, h9b⟩ := extra M 9 1 2 (hM 9 (by norm_num)).2.2
  obtain ⟨h3c, h3d⟩ := (hM 3 (by norm_num)).2.1 e3 h3
  obtain ⟨h7c, h7d⟩ := (hM 7 (by norm_num)).2.1 e7 h7
  obtain ⟨h8c, h8d⟩ := (hM 8 (by norm_num)).2.1 e8 h8
  obtain ⟨h9c, h9d⟩ := (hM 9 (by norm_num)).2.1 e9 h9
  rcases (by omega : e7 = 0 ∨ e7 = 2 ∨ e7 = 4 ∨ e7 = 5 ∨ e7 = 6 ∨ e7 = 8 ∨ e7 = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · skip
    rcases (by omega : e9 = 0 ∨ e9 = 3 ∨ e9 = 4 ∨ e9 = 5 ∨ e9 = 6 ∨ e9 = 7 ∨ e9 = 8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · skip
      exact sound M hN [(7, 0), (9, 0)] [0, 3, 6, 9] [1, 2, 4, 5, 7, 8] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl <;> assumption) (by decide)
    · skip
      exact sound M hN [(7, 0), (9, 3)] [0, 3, 6, 9] [1, 2, 4, 5, 7, 8] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl <;> assumption) (by decide)
    · skip
      exact sound M hN [(7, 0), (9, 4)] [0, 3, 4, 6, 9] [1, 2, 5, 7, 8] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl <;> assumption) (by decide)
    · skip
      exact sound M hN [(7, 0), (9, 5)] [0, 3, 5, 6, 9] [1, 2, 4, 7, 8] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl <;> assumption) (by decide)
    · skip
      exact sound M hN [(7, 0), (9, 6)] [0, 3, 6, 9] [1, 2, 4, 5, 7, 8] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl <;> assumption) (by decide)
    · skip
      rcases (by omega : e8 = 0 ∨ e8 = 1 ∨ e8 = 2 ∨ e8 = 4 ∨ e8 = 5 ∨ e8 = 6 ∨ e8 = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · skip
        exact sound M hN [(7, 0), (9, 7), (8, 0)] [0, 8] [1, 2, 3, 4, 5, 6, 7, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl <;> assumption) (by decide)
      · skip
        exact sound M hN [(7, 0), (9, 7), (8, 1)] [0, 1, 4, 8] [2, 3, 5, 6, 7, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl <;> assumption) (by decide)
      · skip
        exact sound M hN [(7, 0), (9, 7), (8, 2)] [0, 2, 8] [3, 6, 7, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl <;> assumption) (by decide)
      · skip
        exact sound M hN [(7, 0), (9, 7), (8, 4)] [0, 4, 8] [1, 2, 3, 5, 6, 7, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl <;> assumption) (by decide)
      · skip
        exact sound M hN [(7, 0), (9, 7), (8, 5)] [0, 5, 8] [1, 2, 3, 4, 6, 7, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl <;> assumption) (by decide)
      · skip
        exact sound M hN [(7, 0), (9, 7), (8, 6)] [0, 6, 8] [1, 2, 3, 4, 5, 7, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl <;> assumption) (by decide)
      · skip
        rcases (by omega : e3 = 0 ∨ e3 = 2 ∨ e3 = 4 ∨ e3 = 5 ∨ e3 = 6 ∨ e3 = 7 ∨ e3 = 8) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · skip
          exact sound M hN [(7, 0), (9, 7), (8, 9), (3, 0)] [0, 3, 6] [1, 2, 4, 5, 7, 8, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl <;> assumption) (by decide)
        · skip
          exact sound M hN [(7, 0), (9, 7), (8, 9), (3, 2)] [0, 1, 4, 8, 9] [2, 3, 5, 6, 7] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl <;> assumption) (by decide)
        · skip
          exact sound M hN [(7, 0), (9, 7), (8, 9), (3, 4)] [0, 3, 4, 6] [1, 2, 5, 7, 8, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl <;> assumption) (by decide)
        · skip
          exact sound M hN [(7, 0), (9, 7), (8, 9), (3, 5)] [0, 3, 5, 6] [1, 2, 4, 7, 8, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl <;> assumption) (by decide)
        · skip
          exact sound M hN [(7, 0), (9, 7), (8, 9), (3, 6)] [0, 3, 6] [1, 2, 4, 5, 7, 8, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl <;> assumption) (by decide)
        · skip
          exact sound M hN [(7, 0), (9, 7), (8, 9), (3, 7)] [0, 2, 8, 9] [3, 6, 7] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl <;> assumption) (by decide)
        · skip
          exact sound M hN [(7, 0), (9, 7), (8, 9), (3, 8)] [0, 3, 8] [1, 2, 4, 5, 6, 7, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl <;> assumption) (by decide)
    · skip
      exact sound M hN [(7, 0), (9, 8)] [0, 3, 8, 9] [1, 2, 4, 5, 6, 7] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl <;> assumption) (by decide)
  · skip
    exact sound M hN [(7, 2)] [0, 1, 3, 4, 6] [2, 5, 7, 8, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> assumption) (by decide)
  · skip
    exact sound M hN [(7, 4)] [0, 1, 3, 5, 6] [2, 4, 7, 8, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> assumption) (by decide)
  · skip
    exact sound M hN [(7, 5)] [0, 1, 3, 4, 6] [2, 5, 7, 8, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> assumption) (by decide)
  · skip
    exact sound M hN [(7, 6)] [0, 1, 3, 4, 8] [2, 5, 6, 7, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> assumption) (by decide)
  · skip
    exact sound M hN [(7, 8)] [0, 1, 3, 4, 6] [2, 5, 7, 8, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> assumption) (by decide)
  · skip
    exact sound M hN [(7, 9)] [0, 1, 3, 4, 6] [2, 5, 7, 8, 9] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl <;> assumption) (by decide)
