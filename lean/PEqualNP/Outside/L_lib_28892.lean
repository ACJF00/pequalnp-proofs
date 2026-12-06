import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28892_aux

def NN : List (List ℕ) :=
  [[1, 6], [2, 6, 7], [3, 7], [5, 8], [2, 3], [0, 9], [4, 7], [4, 8], [4, 9], [0, 4, 8]]

def nxt (n s k : ℕ) : ℕ := if k + 1 < n then k + 1 else s

def idx (n s : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => nxt n s (idx n s i)

theorem idx_lt {n s : ℕ} (hs : s < n) : ∀ i, idx n s i < n
  | 0 => by simp only [idx]; omega
  | i + 1 => by
    have := idx_lt hs i
    simp only [idx, nxt]
    split <;> omega

theorem getD_mem {L : List ℕ} {k : ℕ} (h : k < L.length) : L.getD k 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem step (M : List (List ℕ)) (A : List (ℕ × ℕ)) (L : List ℕ) (s : ℕ) (hs : s < L.length)
    (hA : ∀ e ∈ A, e.2 ∈ M.getD e.1 [])
    (hN : ∀ v, v < 10 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (hL : ∀ k < L.length, (L.getD k 0, L.getD (nxt L.length s k) 0) ∈ A ∨
      (L.getD k 0 < 10 ∧ L.getD (nxt L.length s k) 0 ∈ NN.getD (L.getD k 0) []))
    (i : ℕ) : L.getD (idx L.length s (i + 1)) 0 ∈ M.getD (L.getD (idx L.length s i) 0) [] := by
  show L.getD (nxt L.length s (idx L.length s i)) 0 ∈ M.getD (L.getD (idx L.length s i) 0) []
  rcases hL _ (idx_lt hs i) with h | ⟨h1, h2⟩
  · exact hA _ h
  · exact hN _ h1 _ h2

theorem leaf (M : List (List ℕ)) (A : List (ℕ × ℕ)) (L1 : List ℕ) (s1 : ℕ) (L2 : List ℕ) (s2 : ℕ)
    (hA : ∀ e ∈ A, e.2 ∈ M.getD e.1 [])
    (hN : ∀ v, v < 10 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [])
    (hs1 : s1 < L1.length) (hs2 : s2 < L2.length)
    (h1 : ∀ k < L1.length, (L1.getD k 0, L1.getD (nxt L1.length s1 k) 0) ∈ A ∨
      (L1.getD k 0 < 10 ∧ L1.getD (nxt L1.length s1 k) 0 ∈ NN.getD (L1.getD k 0) []))
    (h2 : ∀ k < L2.length, (L2.getD k 0, L2.getD (nxt L2.length s2 k) 0) ∈ A ∨
      (L2.getD k 0 < 10 ∧ L2.getD (nxt L2.length s2 k) 0 ∈ NN.getD (L2.getD k 0) []))
    (h01 : L1.getD 0 0 = 0) (h02 : L2.getD 0 0 = 4)
    (hd : ∀ a ∈ L1, ∀ b ∈ L2, a ≠ b) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  ⟨fun i => L1.getD (idx L1.length s1 i) 0, fun i => L2.getD (idx L2.length s2 i) 0, h01, h02,
    fun i => ⟨step M A L1 s1 hs1 hA hN h1 i, step M A L2 s2 hs2 hA hN h2 i⟩,
    fun i j => hd _ (getD_mem (idx_lt hs1 i)) _ (getD_mem (idx_lt hs2 j))⟩

theorem hA1 {M : List (List ℕ)} {a b : ℕ} (h : b ∈ M.getD a []) :
    ∀ e ∈ [(a, b)], e.2 ∈ M.getD e.1 [] := by
  intro e he
  rw [List.mem_singleton] at he
  subst he; exact h

theorem hA2 {M : List (List ℕ)} {a b c d : ℕ} (h : b ∈ M.getD a []) (h' : d ∈ M.getD c []) :
    ∀ e ∈ [(a, b), (c, d)], e.2 ∈ M.getD e.1 [] := by
  intro e he
  rcases List.mem_cons.1 he with he | he
  · subst he; exact h
  · rw [List.mem_singleton] at he
    subst he; exact h'

theorem extra(l1 l2 : List ℕ) (h : 3 ≤ l2.toFinset.card) (hc : l1.toFinset.card ≤ 2) :
    ∃ w ∈ l2, w ∉ l1 := by
  by_contra hne
  have hsub : l2.toFinset ⊆ l1.toFinset := fun x hx => by
    simp only [List.mem_toFinset] at hx ⊢
    by_contra hx1
    exact hne ⟨x, hx, hx1⟩
  have := Finset.card_le_card hsub
  omega

end PEqualNP.Outside.L_lib_28892_aux

open PEqualNP.Outside.L_lib_28892_aux in
theorem PEqualNP.Outside.L_lib_28892 : let N : List (List ℕ) := [[1, 6], [2, 6, 7], [3, 7], [5, 8], [2, 3], [0, 9], [4, 7], [4, 8], [4, 9], [0, 4, 8]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ hM
  have hN : ∀ v, v < 10 → ∀ w ∈ NN.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  obtain ⟨w, hw, hwn⟩ := extra (NN.getD 2 []) (M.getD 2 []) (hM 2 (by norm_num)).2.2 (by decide)
  obtain ⟨hlt, hne⟩ := (hM 2 (by norm_num)).2.1 w hw
  interval_cases w
  · exact leaf M [(2, 0)] [0, 1, 2] 0 [4, 3, 8] 0 (hA1 hw) hN (by decide) (by decide)
      (by decide) (by decide) rfl rfl (by decide)
  · exact leaf M [(2, 1)] [0, 1, 2] 1 [4, 3, 8] 0 (hA1 hw) hN (by decide) (by decide)
      (by decide) (by decide) rfl rfl (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hwn
  · exact leaf M [(2, 4)] [0, 1, 7, 8, 9] 0 [4, 2] 0 (hA1 hw) hN (by decide) (by decide)
      (by decide) (by decide) rfl rfl (by decide)
  · exact leaf M [(2, 5)] [0, 1, 2, 5] 0 [4, 3, 8] 0 (hA1 hw) hN (by decide) (by decide)
      (by decide) (by decide) rfl rfl (by decide)
  · exact leaf M [(2, 6)] [0, 1, 7, 8, 9] 0 [4, 2, 6] 0 (hA1 hw) hN (by decide) (by decide)
      (by decide) (by decide) rfl rfl (by decide)
  · exact absurd (by decide) hwn
  · obtain ⟨u, hu, hun⟩ := extra (NN.getD 7 []) (M.getD 7 []) (hM 7 (by norm_num)).2.2 (by decide)
    obtain ⟨hult, hune⟩ := (hM 7 (by norm_num)).2.1 u hu
    interval_cases u
    · exact leaf M [(2, 8), (7, 0)] [0, 1, 7] 0 [4, 2, 8] 0 (hA2 hw hu) hN (by decide)
        (by decide) (by decide) (by decide) rfl rfl (by decide)
    · exact leaf M [(2, 8), (7, 1)] [0, 1, 7] 1 [4, 2, 8] 0 (hA2 hw hu) hN (by decide)
        (by decide) (by decide) (by decide) rfl rfl (by decide)
    · exact leaf M [(2, 8), (7, 2)] [0, 1, 2, 7] 2 [4, 3, 8] 0 (hA2 hw hu) hN (by decide)
        (by decide) (by decide) (by decide) rfl rfl (by decide)
    · exact leaf M [(2, 8), (7, 3)] [0, 1, 7, 3, 5] 0 [4, 2, 8] 0 (hA2 hw hu) hN (by decide)
        (by decide) (by decide) (by decide) rfl rfl (by decide)
    · exact absurd (by decide) hun
    · exact leaf M [(2, 8), (7, 5)] [0, 1, 7, 5] 0 [4, 2, 8] 0 (hA2 hw hu) hN (by decide)
        (by decide) (by decide) (by decide) rfl rfl (by decide)
    · exact leaf M [(2, 8), (7, 6)] [0, 6, 7] 1 [4, 2, 8] 0 (hA2 hw hu) hN (by decide)
        (by decide) (by decide) (by decide) rfl rfl (by decide)
    · exact absurd rfl hune
    · exact absurd (by decide) hun
    · exact leaf M [(2, 8), (7, 9)] [0, 1, 7, 9] 0 [4, 2, 8] 0 (hA2 hw hu) hN (by decide)
        (by decide) (by decide) (by decide) rfl rfl (by decide)
  · exact leaf M [(2, 9)] [0, 1, 2, 9] 0 [4, 3, 8] 0 (hA1 hw) hN (by decide) (by decide)
      (by decide) (by decide) rfl rfl (by decide)
