import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28950_aux

def NN : List (List ℕ) := [[3, 4, 5, 6, 7], [2, 8], [0, 9], [1, 2, 4, 5, 6, 7], [1, 2, 5, 6, 7], [1, 2, 6, 7], [1, 2, 7], [1, 2], [0, 2], [0, 1]]

def Narcs : List (ℕ × ℕ) :=
  [(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,8),(2,0),(2,9),(3,1),(3,2),(3,4),(3,5),(3,6),(3,7),
   (4,1),(4,2),(4,5),(4,6),(4,7),(5,1),(5,2),(5,6),(5,7),(6,1),(6,2),(6,7),(7,1),(7,2),(8,0),(8,2),(9,0),(9,1)]

theorem narcs_ok : ∀ e ∈ Narcs, e.1 < 10 ∧ e.2 ∈ NN.getD e.1 [] := by decide

def lk (t : List (ℕ × ℕ)) (x : ℕ) : ℕ := (t.lookup x).getD 0

theorem walk (M : List (List ℕ)) (f : ℕ → ℕ) (S : List ℕ) (s : ℕ) (hs : s ∈ S)
    (h : ∀ x ∈ S, f x ∈ S ∧ f x ∈ M.getD x []) :
    ∀ i, f^[i] s ∈ S ∧ f^[i+1] s ∈ M.getD (f^[i] s) [] := by
  have hi : ∀ i, f^[i] s ∈ S := by
    intro i
    induction i with
    | zero => simpa using hs
    | succ n ih => rw [Function.iterate_succ_apply']; exact (h _ ih).1
  intro i
  refine ⟨hi i, ?_⟩
  rw [Function.iterate_succ_apply']
  exact (h _ (hi i)).2

theorem finish (M : List (List ℕ)) (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 [])
    (tp tq : List (ℕ × ℕ))
    (hc : 7 ∈ tp.map Prod.fst ∧ 8 ∈ tq.map Prod.fst ∧
      (∀ x ∈ tp.map Prod.fst, lk tp x ∈ tp.map Prod.fst ∧ (x, lk tp x) ∈ E) ∧
      (∀ x ∈ tq.map Prod.fst, lk tq x ∈ tq.map Prod.fst ∧ (x, lk tq x) ∈ E) ∧
      (∀ x ∈ tp.map Prod.fst, x ∉ tq.map Prod.fst)) :
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨h7, h8, hp, hq, hd⟩ := hc
  have hp' : ∀ x ∈ tp.map Prod.fst, lk tp x ∈ tp.map Prod.fst ∧ lk tp x ∈ M.getD x [] :=
    fun x hx => ⟨(hp x hx).1, hE _ (hp x hx).2⟩
  have hq' : ∀ x ∈ tq.map Prod.fst, lk tq x ∈ tq.map Prod.fst ∧ lk tq x ∈ M.getD x [] :=
    fun x hx => ⟨(hq x hx).1, hE _ (hq x hx).2⟩
  refine ⟨fun i => (lk tp)^[i] 7, fun i => (lk tq)^[i] 8, rfl, rfl,
    fun i => ⟨(walk M _ _ _ h7 hp' i).2, (walk M _ _ _ h8 hq' i).2⟩, ?_⟩
  intro i j hij
  have a := (walk M _ _ _ h7 hp' i).1
  have b := (walk M _ _ _ h8 hq' j).1
  simp only at hij
  rw [hij] at a
  exact hd _ a b

theorem mkE (M : List (List ℕ)) (hN : ∀ u, u < 10 → ∀ w ∈ NN.getD u [], w ∈ M.getD u [])
    (ex : List (ℕ × ℕ)) (hex : ∀ e ∈ ex, e.2 ∈ M.getD e.1 []) :
    ∀ e ∈ Narcs ++ ex, e.2 ∈ M.getD e.1 [] := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact hN _ (narcs_ok e h).1 _ (narcs_ok e h).2
  · exact hex e h

theorem extra (L : List ℕ) (x y : ℕ) (hc : 3 ≤ L.toFinset.card) : ∃ a ∈ L, a ≠ x ∧ a ≠ y := by
  by_contra hn
  push_neg at hn
  have hs : L.toFinset ⊆ {x, y} := by
    intro a ha
    rw [List.mem_toFinset] at ha
    by_cases h : a = x
    · simp [h]
    · simp [hn a ha h]
  have h1 := Finset.card_le_card hs
  have h2 : ({x, y} : Finset ℕ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  omega

end PEqualNP.Outside.L_lib_28950_aux

open PEqualNP.Outside.L_lib_28950_aux in
theorem PEqualNP.Outside.L_lib_28950 : let N : List (List ℕ) := [[3, 4, 5, 6, 7], [2, 8], [0, 9], [1, 2, 4, 5, 6, 7], [1, 2, 5, 6, 7], [1, 2, 6, 7], [1, 2, 7], [1, 2], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  have hN : ∀ u, u < 10 → ∀ w ∈ NN.getD u [], w ∈ M.getD u [] := fun u hu => (h u hu).1
  obtain ⟨a, ha, ha2, ha8⟩ := extra _ 2 8 (h 1 (by norm_num)).2.2
  have ha' := (h 1 (by norm_num)).2.1 a ha
  obtain ⟨ha10, ha1⟩ := ha'
  have hE1 := mkE M hN [(1, a)] (by simpa using ha)
  interval_cases a
  · -- a = 0
    obtain ⟨b, hb, hb0, hb1⟩ := extra _ 0 1 (h 9 (by norm_num)).2.2
    obtain ⟨hb10, hb9⟩ := (h 9 (by norm_num)).2.1 b hb
    have hE2 := mkE M hN [(1, 0), (9, b)] (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ha
      · exact hb)
    interval_cases b
    · omega
    · omega
    · exact finish M _ hE2 [(7,1),(1,0),(0,7)] [(8,2),(2,9),(9,2)] (by decide)
    · exact finish M _ hE2 [(7,1),(1,0),(0,7)] [(8,2),(2,9),(9,3),(3,2)] (by decide)
    · exact finish M _ hE2 [(7,1),(1,0),(0,7)] [(8,2),(2,9),(9,4),(4,2)] (by decide)
    · exact finish M _ hE2 [(7,1),(1,0),(0,7)] [(8,2),(2,9),(9,5),(5,2)] (by decide)
    · exact finish M _ hE2 [(7,1),(1,0),(0,7)] [(8,2),(2,9),(9,6),(6,2)] (by decide)
    · exact finish M _ hE2 [(7,2),(2,9),(9,7)] [(8,0),(0,3),(3,1),(1,0)] (by decide)
    · exact finish M _ hE2 [(7,1),(1,0),(0,7)] [(8,2),(2,9),(9,8)] (by decide)
    · omega
  · omega
  · omega
  · exact finish M _ hE1 [(7,1),(1,3),(3,1)] [(8,0),(0,4),(4,2),(2,0)] (by decide)
  · exact finish M _ hE1 [(7,1),(1,4),(4,1)] [(8,0),(0,3),(3,2),(2,0)] (by decide)
  · exact finish M _ hE1 [(7,1),(1,5),(5,1)] [(8,0),(0,3),(3,2),(2,0)] (by decide)
  · exact finish M _ hE1 [(7,1),(1,6),(6,1)] [(8,0),(0,3),(3,2),(2,0)] (by decide)
  · exact finish M _ hE1 [(7,1),(1,7)] [(8,0),(0,3),(3,2),(2,0)] (by decide)
  · omega
  · exact finish M _ hE1 [(7,1),(1,9),(9,1)] [(8,0),(0,3),(3,2),(2,0)] (by decide)
