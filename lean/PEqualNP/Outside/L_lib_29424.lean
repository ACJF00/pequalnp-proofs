import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29424_aux

def N0 : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 6], [6, 7], [7, 16], [8, 17], [18, 19], [10, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [7, 8], [8, 9], [9, 10, 19], [9, 10], [0, 10]]

def orb (F : List ℕ) : ℕ → ℕ → List ℕ
  | 0, s => [s]
  | k + 1, s => s :: orb F k (F.getD s 0)

def arcOK (E : List (ℕ × ℕ)) (v w : ℕ) : Bool :=
  decide (w ∈ N0.getD v []) || decide ((v, w) ∈ E)

def leafOK (F : List ℕ) (E : List (ℕ × ℕ)) : Bool :=
  (orb F 21 17).all (fun a => (orb F 21 20).all (fun b => a != b)) &&
  (orb F 21 17).all (fun v => decide (F.getD v 0 ∈ orb F 21 17) && arcOK E v (F.getD v 0)) &&
  (orb F 21 20).all (fun v => decide (F.getD v 0 ∈ orb F 21 20) && arcOK E v (F.getD v 0)) &&
  decide (17 ∈ orb F 21 17) && decide (20 ∈ orb F 21 20)

def Goal (M : List (List ℕ)) : Prop :=
  ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def Hyp (M : List (List ℕ)) : Prop :=
  ∀ v : ℕ, v < 21 → (∀ w ∈ N0.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧
    3 ≤ (M.getD v []).toFinset.card

theorem N0_lt (v w : ℕ) (h : w ∈ N0.getD v []) : v < 21 := by
  by_contra hc
  rw [List.getD_eq_default _ _ (by simp [N0]; omega)] at h
  simp at h

theorem arc_mem {M : List (List ℕ)} {E : List (ℕ × ℕ)} {v w : ℕ} (hM : Hyp M)
    (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 []) (h : arcOK E v w = true) : w ∈ M.getD v [] := by
  unfold arcOK at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact (hM v (N0_lt v w h)).1 w h
  · exact hE _ h

theorem leaf_sound {M : List (List ℕ)} {E : List (ℕ × ℕ)} {F : List ℕ} (hM : Hyp M)
    (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 []) (h : leafOK F E = true) : Goal M := by
  unfold leafOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hAB, hA⟩, hB⟩, h17⟩, h20⟩ := h
  have hp : ∀ i, (fun v => F.getD v 0)^[i] 17 ∈ orb F 21 17 := by
    intro i
    induction i with
    | zero => exact h17
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hA _ ih).1
  have hq : ∀ i, (fun v => F.getD v 0)^[i] 20 ∈ orb F 21 20 := by
    intro i
    induction i with
    | zero => exact h20
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hB _ ih).1
  refine ⟨fun i => (fun v => F.getD v 0)^[i] 17, fun i => (fun v => F.getD v 0)^[i] 20,
    rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j => hAB _ (hp i) _ (hq j)⟩
  · show (fun v => F.getD v 0)^[i + 1] 17 ∈ _
    rw [Function.iterate_succ_apply']
    exact arc_mem hM hE (hA _ (hp i)).2
  · show (fun v => F.getD v 0)^[i + 1] 20 ∈ _
    rw [Function.iterate_succ_apply']
    exact arc_mem hM hE (hB _ (hq i)).2

theorem extra {M : List (List ℕ)} {x : ℕ} (hM : Hyp M) (hx : x < 21)
    (hlen : (N0.getD x []).length ≤ 2) : ∃ w ∈ M.getD x [], w ∉ N0.getD x [] := by
  by_contra hc
  push_neg at hc
  have hsub : (M.getD x []).toFinset ⊆ (N0.getD x []).toFinset := by
    intro w hw
    simp only [List.mem_toFinset] at hw ⊢
    exact hc w hw
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le (N0.getD x [])
  have h3 := (hM x hx).2.2
  omega

theorem step {M : List (List ℕ)} (hM : Hyp M) (x : ℕ) (hx : x < 21)
    (hlen : (N0.getD x []).length ≤ 2) (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 [])
    (h : ∀ w, w < 21 → w ≠ x → w ∉ N0.getD x [] →
      (∀ e ∈ E ++ [(x, w)], e.2 ∈ M.getD e.1 []) → Goal M) : Goal M := by
  obtain ⟨w, hwM, hwN⟩ := extra hM hx hlen
  obtain ⟨hw21, hwx⟩ := (hM x hx).2.1 w hwM
  refine h w hw21 hwx hwN ?_
  intro e he
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with he | rfl
  · exact hE e he
  · exact hwM
theorem nd1 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0), (3, 0), (13, 0), (10, 13)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 1 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [12, 0, 14, 4, 5, 6, 7, 8, 18, 0, 13, 0, 1, 2, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 3, 14, 0, 5, 6, 7, 8, 18, 0, 13, 0, 1, 2, 4, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 4, 15, 0, 5, 6, 7, 8, 18, 0, 1, 0, 2, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 5, 15, 0, 0, 6, 7, 8, 18, 0, 1, 0, 2, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 6, 15, 0, 5, 7, 16, 17, 18, 0, 1, 0, 2, 0, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 7, 15, 0, 0, 0, 0, 8, 18, 0, 1, 0, 2, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 8, 15, 0, 6, 0, 16, 17, 18, 0, 1, 0, 2, 0, 0, 4, 7, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 9, 14, 4, 5, 6, 7, 8, 18, 0, 13, 0, 1, 2, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 10, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 0, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 11, 15, 0, 6, 0, 16, 0, 19, 0, 1, 1, 2, 0, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 12, 14, 4, 5, 6, 7, 8, 18, 0, 13, 0, 1, 2, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 14, 15, 0, 5, 6, 7, 8, 18, 0, 1, 0, 2, 0, 4, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 15, 14, 0, 5, 6, 7, 8, 18, 0, 1, 0, 2, 0, 3, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 16, 15, 0, 6, 0, 7, 17, 18, 0, 1, 0, 2, 0, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 17, 14, 4, 5, 6, 7, 8, 18, 0, 13, 0, 1, 2, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 18, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 0, 0, 4, 8, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 19, 15, 0, 6, 0, 16, 0, 18, 0, 1, 0, 2, 0, 0, 4, 8, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 20, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 0, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)

theorem nd2 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0), (3, 0), (13, 0)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 10 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 13, 14, 4, 5, 6, 7, 8, 18, 0, 2, 0, 1, 0, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 0, 4, 5, 6, 7, 8, 18, 0, 3, 0, 1, 0, 0, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 5, 6, 7, 8, 18, 0, 4, 0, 2, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 0, 6, 7, 8, 18, 0, 5, 0, 2, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 5, 7, 16, 17, 18, 0, 6, 0, 2, 0, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 0, 0, 0, 8, 18, 0, 7, 0, 2, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 6, 0, 16, 17, 18, 0, 8, 0, 2, 0, 0, 4, 7, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 0, 10, 9, 1, 0, 0, 3, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [12, 13, 14, 4, 5, 6, 7, 8, 18, 0, 11, 2, 1, 0, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 0, 12, 1, 2, 0, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact nd1 hM hE2
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 5, 6, 7, 8, 18, 0, 14, 0, 2, 0, 4, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 14, 0, 5, 6, 7, 8, 18, 0, 15, 0, 2, 0, 3, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 6, 0, 7, 17, 18, 0, 16, 0, 2, 0, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 0, 10, 17, 1, 0, 0, 3, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 6, 0, 16, 0, 19, 0, 18, 0, 2, 0, 0, 4, 8, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 6, 0, 16, 0, 18, 0, 19, 0, 2, 0, 0, 4, 8, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 6, 0, 16, 0, 19, 0, 20, 0, 2, 0, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)

theorem nd3 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0), (3, 0)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 13 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact nd2 hM hE2
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 1, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 5, 6, 7, 8, 18, 0, 1, 0, 2, 4, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 0, 6, 7, 8, 18, 0, 1, 0, 2, 5, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 5, 7, 16, 17, 18, 0, 1, 0, 2, 6, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 0, 0, 0, 8, 18, 0, 1, 0, 2, 7, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 6, 0, 16, 17, 18, 0, 1, 0, 2, 8, 0, 4, 7, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 0, 0, 0, 0, 0, 0, 10, 1, 2, 0, 9, 3, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 10, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 6, 0, 16, 0, 19, 0, 1, 1, 2, 11, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 0, 1, 2, 1, 12, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 5, 6, 7, 8, 18, 0, 1, 0, 2, 14, 4, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 14, 0, 5, 6, 7, 8, 18, 0, 1, 0, 2, 15, 3, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 6, 0, 7, 17, 18, 0, 1, 0, 2, 16, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 0, 0, 0, 0, 0, 0, 10, 1, 2, 0, 17, 3, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 18, 0, 4, 8, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 6, 0, 16, 0, 18, 0, 1, 0, 2, 19, 0, 4, 8, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 20, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)

theorem nd4 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0), (3, 2), (12, 10)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 19 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 1, 2, 0, 3, 4, 0, 8, 9, 19, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 2, 0, 0, 0, 0, 19, 0, 0, 12, 10, 3, 0, 3, 0, 8, 0, 1, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 1, 2, 0, 3, 4, 0, 8, 9, 19, 2, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 15, 2, 0, 0, 0, 0, 19, 0, 0, 12, 10, 0, 0, 3, 0, 8, 0, 3, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 1, 2, 0, 3, 4, 0, 8, 9, 19, 4, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 2, 0, 7, 0, 8, 19, 0, 0, 1, 0, 0, 3, 0, 0, 8, 0, 5, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 1, 2, 0, 3, 4, 0, 8, 9, 19, 6, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 2, 0, 0, 0, 8, 19, 0, 0, 1, 0, 0, 3, 0, 0, 8, 0, 7, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 1, 2, 0, 3, 4, 0, 8, 9, 19, 8, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 1, 2, 0, 3, 4, 0, 8, 9, 19, 11, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 1, 2, 2, 3, 4, 0, 8, 9, 19, 12, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 15, 2, 0, 0, 0, 0, 19, 0, 0, 12, 10, 3, 0, 3, 0, 8, 0, 13, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 1, 2, 0, 3, 4, 0, 8, 9, 19, 14, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 1, 2, 0, 3, 4, 4, 8, 9, 19, 15, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 1, 2, 0, 3, 4, 0, 8, 9, 19, 16, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 2, 0, 0, 0, 0, 19, 0, 0, 1, 0, 0, 3, 0, 0, 8, 0, 17, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 1, 2, 0, 3, 4, 0, 8, 9, 19, 18, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 1, 2, 0, 3, 4, 0, 8, 9, 19, 20, 0]) (by decide +kernel)

theorem nd5 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0), (3, 2)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 12 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 4, 5, 6, 7, 8, 18, 0, 1, 0, 0, 0, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 5, 6, 7, 16, 17, 18, 0, 1, 0, 3, 0, 4, 0, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 2, 6, 0, 16, 0, 19, 0, 1, 0, 4, 0, 3, 0, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 4, 6, 7, 16, 17, 18, 0, 1, 0, 5, 0, 3, 0, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 2, 0, 0, 16, 0, 19, 0, 1, 0, 6, 0, 3, 0, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 4, 5, 6, 16, 17, 18, 0, 1, 0, 7, 0, 3, 0, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 2, 0, 0, 0, 0, 19, 0, 1, 0, 8, 0, 3, 0, 0, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 4, 5, 6, 7, 8, 18, 0, 1, 0, 9, 0, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact nd4 hM hE2
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 4, 5, 6, 7, 8, 18, 0, 1, 12, 11, 0, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 5, 6, 7, 16, 17, 18, 0, 1, 0, 13, 3, 4, 0, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 2, 15, 2, 6, 0, 16, 0, 19, 0, 1, 0, 14, 0, 4, 3, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 2, 6, 0, 16, 0, 19, 0, 1, 0, 15, 0, 3, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 2, 0, 0, 0, 0, 19, 0, 1, 0, 16, 0, 3, 0, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 4, 5, 6, 7, 8, 18, 0, 1, 0, 17, 0, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 4, 5, 6, 7, 8, 19, 0, 1, 0, 18, 0, 3, 0, 0, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 4, 5, 6, 7, 8, 18, 0, 1, 0, 19, 0, 3, 0, 0, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 2, 0, 0, 0, 0, 0, 10, 1, 12, 20, 3, 0, 3, 0, 9, 0, 0, 0]) (by decide +kernel)

theorem nd6 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0), (3, 7)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 5 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 7, 5, 0, 0, 8, 18, 0, 1, 0, 2, 3, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 1, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 7, 5, 2, 0, 8, 18, 0, 1, 0, 2, 3, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 3, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 7, 5, 4, 0, 8, 18, 0, 1, 0, 2, 3, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 8, 16, 17, 18, 0, 1, 0, 2, 3, 0, 4, 7, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 7, 5, 9, 0, 8, 18, 0, 1, 0, 2, 3, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 10, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 11, 16, 0, 19, 0, 1, 1, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 7, 5, 12, 0, 8, 18, 0, 1, 0, 2, 3, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 13, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 14, 16, 0, 19, 0, 1, 0, 2, 3, 3, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 7, 5, 15, 0, 8, 18, 0, 1, 0, 2, 3, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 16, 7, 17, 18, 0, 1, 0, 2, 3, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 7, 5, 17, 0, 8, 18, 0, 1, 0, 2, 3, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 18, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 19, 16, 0, 18, 0, 1, 0, 2, 3, 0, 4, 8, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 20, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)

theorem nd7 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0), (3, 9), (7, 9), (5, 9), (17, 20), (13, 0), (10, 13)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 1 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [12, 0, 14, 4, 5, 6, 7, 8, 18, 0, 13, 0, 1, 2, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 3, 14, 9, 5, 6, 7, 8, 18, 0, 13, 0, 1, 2, 4, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 4, 15, 9, 5, 6, 7, 8, 18, 0, 1, 0, 2, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 5, 15, 9, 0, 6, 7, 8, 18, 0, 1, 0, 2, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 6, 15, 0, 5, 9, 7, 8, 18, 0, 1, 0, 2, 0, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 7, 15, 0, 5, 9, 0, 8, 18, 0, 1, 0, 2, 0, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 8, 15, 0, 6, 0, 16, 17, 18, 0, 1, 0, 2, 0, 0, 4, 7, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 9, 14, 4, 5, 6, 7, 8, 18, 0, 13, 0, 1, 2, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 10, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 0, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 11, 15, 0, 6, 0, 16, 0, 19, 0, 1, 1, 2, 0, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 12, 14, 4, 5, 6, 7, 8, 18, 0, 13, 0, 1, 2, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 14, 15, 9, 5, 6, 7, 8, 18, 0, 1, 0, 2, 0, 4, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 15, 14, 9, 5, 6, 7, 8, 18, 0, 1, 0, 2, 0, 3, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 16, 15, 0, 6, 0, 7, 17, 18, 0, 1, 0, 2, 0, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 17, 14, 4, 5, 6, 7, 8, 18, 0, 13, 0, 1, 2, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 18, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 0, 0, 4, 8, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 19, 15, 0, 6, 0, 16, 0, 18, 0, 1, 0, 2, 0, 0, 4, 8, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 20, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 0, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)

theorem nd8 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0), (3, 9), (7, 9), (5, 9), (17, 20), (13, 0)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 10 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 13, 14, 4, 5, 6, 7, 8, 18, 0, 2, 0, 1, 0, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 0, 4, 5, 6, 7, 8, 18, 0, 3, 0, 1, 0, 0, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 9, 5, 6, 7, 8, 18, 0, 4, 0, 2, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 9, 0, 6, 7, 8, 18, 0, 5, 0, 2, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 5, 9, 7, 8, 18, 0, 6, 0, 2, 0, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 5, 9, 0, 8, 18, 0, 7, 0, 2, 0, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 6, 0, 16, 17, 18, 0, 8, 0, 2, 0, 0, 4, 7, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 0, 10, 9, 1, 0, 0, 0, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [12, 13, 14, 4, 5, 6, 7, 8, 18, 0, 11, 2, 1, 0, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 0, 12, 1, 2, 0, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact nd7 hM hE2
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 9, 5, 6, 7, 8, 18, 0, 14, 0, 2, 0, 4, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 14, 9, 5, 6, 7, 8, 18, 0, 15, 0, 2, 0, 3, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 6, 0, 7, 17, 18, 0, 16, 0, 2, 0, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 0, 10, 17, 1, 0, 0, 0, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 6, 0, 16, 0, 19, 0, 18, 0, 2, 0, 0, 4, 8, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 6, 0, 16, 0, 18, 0, 19, 0, 2, 0, 0, 4, 8, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 6, 0, 16, 0, 19, 0, 20, 0, 2, 0, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)

theorem nd9 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0), (3, 9), (7, 9), (5, 9), (17, 20), (13, 9), (10, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 19 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 1, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 2, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 3, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 4, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 5, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 6, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 7, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 8, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 11, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 1, 0, 3, 0, 0, 9, 19, 12, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 2, 3, 0, 0, 9, 19, 13, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 14, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 3, 0, 9, 19, 15, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 7, 9, 19, 16, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 10, 0, 1, 0, 0, 3, 0, 0, 8, 0, 17, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 18, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 20, 0]) (by decide +kernel)

theorem nd10 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0), (3, 9), (7, 9), (5, 9), (17, 20), (13, 9), (10, 13)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 1 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [12, 0, 14, 4, 5, 6, 7, 8, 18, 0, 13, 0, 1, 2, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 3, 14, 9, 5, 6, 7, 8, 18, 0, 13, 0, 1, 2, 4, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 4, 15, 9, 5, 6, 7, 8, 18, 0, 1, 0, 2, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 5, 15, 9, 0, 6, 7, 8, 18, 0, 1, 0, 2, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 6, 15, 0, 5, 9, 7, 8, 18, 0, 1, 0, 2, 0, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 7, 15, 0, 5, 9, 0, 8, 18, 0, 1, 0, 2, 0, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 8, 15, 0, 6, 0, 16, 17, 18, 0, 1, 0, 2, 0, 0, 4, 7, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 9, 14, 4, 5, 6, 7, 8, 18, 0, 13, 0, 1, 2, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 10, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 0, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 11, 15, 0, 6, 0, 16, 0, 19, 0, 1, 1, 2, 0, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 12, 14, 4, 5, 6, 7, 8, 18, 0, 13, 0, 1, 2, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 14, 15, 9, 5, 6, 7, 8, 18, 0, 1, 0, 2, 0, 4, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 15, 14, 9, 5, 6, 7, 8, 18, 0, 1, 0, 2, 0, 3, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 16, 15, 0, 6, 0, 7, 17, 18, 0, 1, 0, 2, 0, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 17, 14, 4, 5, 6, 7, 8, 18, 0, 13, 0, 1, 2, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 18, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 0, 0, 4, 8, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 19, 15, 0, 6, 0, 16, 0, 18, 0, 1, 0, 2, 0, 0, 4, 8, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 20, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 0, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)

theorem nd11 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0), (3, 9), (7, 9), (5, 9), (17, 20), (13, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 10 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 13, 14, 4, 5, 6, 7, 8, 18, 0, 2, 0, 1, 9, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 0, 4, 5, 6, 7, 8, 18, 0, 3, 0, 1, 9, 0, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 9, 5, 6, 7, 8, 18, 0, 4, 0, 2, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 9, 0, 6, 7, 8, 18, 0, 5, 0, 2, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 5, 9, 7, 8, 18, 0, 6, 0, 2, 0, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 5, 9, 0, 8, 18, 0, 7, 0, 2, 0, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 6, 0, 16, 17, 18, 0, 8, 0, 2, 0, 0, 4, 7, 9, 10, 0, 10]) (by decide +kernel)
  · exact nd9 hM hE2
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [12, 13, 14, 4, 5, 6, 7, 8, 18, 0, 11, 2, 1, 9, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 0, 12, 1, 2, 9, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact nd10 hM hE2
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 9, 5, 6, 7, 8, 18, 0, 14, 0, 2, 0, 4, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 14, 9, 5, 6, 7, 8, 18, 0, 15, 0, 2, 0, 3, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 6, 0, 7, 17, 18, 0, 16, 0, 2, 0, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 20, 17, 1, 0, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 6, 0, 16, 0, 19, 0, 18, 0, 2, 0, 0, 4, 8, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 6, 0, 16, 0, 18, 0, 19, 0, 2, 0, 0, 4, 8, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 0, 15, 0, 6, 0, 16, 0, 19, 0, 20, 0, 2, 0, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)

theorem nd12 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0), (3, 9), (7, 9), (5, 9), (17, 20)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 13 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact nd8 hM hE2
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 1, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 9, 5, 6, 7, 8, 18, 0, 1, 0, 2, 4, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 9, 0, 6, 7, 8, 18, 0, 1, 0, 2, 5, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 5, 9, 7, 8, 18, 0, 1, 0, 2, 6, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 5, 9, 0, 8, 18, 0, 1, 0, 2, 7, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 6, 0, 16, 17, 18, 0, 1, 0, 2, 8, 0, 4, 7, 9, 10, 0, 10]) (by decide +kernel)
  · exact nd11 hM hE2
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 10, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 6, 0, 16, 0, 19, 0, 1, 1, 2, 11, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 0, 1, 2, 1, 12, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 9, 5, 6, 7, 8, 18, 0, 1, 0, 2, 14, 4, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 14, 9, 5, 6, 7, 8, 18, 0, 1, 0, 2, 15, 3, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 6, 0, 7, 17, 18, 0, 1, 0, 2, 16, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 9, 19, 20, 1, 2, 0, 17, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 18, 0, 4, 8, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 6, 0, 16, 0, 18, 0, 1, 0, 2, 19, 0, 4, 8, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 0, 6, 0, 16, 0, 19, 0, 1, 0, 2, 20, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)

theorem nd13 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0), (3, 9), (7, 9), (5, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 17 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 9, 16, 17, 0, 10, 1, 0, 2, 3, 0, 4, 7, 0, 0, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 0, 2, 0, 3, 4, 0, 8, 1, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 9, 16, 17, 0, 10, 0, 1, 0, 3, 0, 4, 7, 2, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 17, 18, 10, 0, 1, 0, 0, 4, 0, 8, 3, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 9, 16, 17, 0, 10, 0, 1, 0, 0, 3, 0, 7, 4, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 6, 7, 16, 17, 18, 10, 0, 1, 0, 0, 3, 0, 8, 5, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 9, 16, 17, 0, 10, 0, 1, 0, 0, 3, 0, 7, 6, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 17, 18, 10, 0, 1, 0, 0, 3, 0, 8, 7, 9, 0, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 20, 1, 2, 0, 3, 4, 0, 8, 10, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 13, 15, 5, 6, 9, 16, 17, 0, 10, 1, 12, 2, 3, 0, 4, 7, 11, 0, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 9, 16, 17, 0, 10, 0, 1, 2, 3, 0, 4, 7, 12, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 17, 18, 10, 0, 1, 0, 3, 4, 0, 8, 13, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 6, 9, 16, 17, 0, 10, 0, 1, 0, 3, 15, 4, 7, 14, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 9, 16, 17, 0, 10, 0, 1, 0, 0, 3, 4, 7, 15, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 9, 0, 17, 0, 10, 0, 1, 0, 0, 3, 0, 7, 16, 0, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 19, 20, 1, 2, 0, 3, 4, 0, 8, 18, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 20, 1, 2, 0, 3, 4, 0, 8, 19, 9, 10, 0]) (by decide +kernel)
  · exact nd12 hM hE2

theorem nd14 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0), (3, 9), (7, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 5 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 0, 0, 0, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 1, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 2, 0, 0, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 3, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 4, 0, 0, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 8, 16, 17, 18, 0, 1, 0, 2, 3, 0, 4, 7, 9, 10, 0, 10]) (by decide +kernel)
  · exact nd13 hM hE2
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 10, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 11, 16, 0, 19, 0, 1, 1, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 12, 16, 0, 19, 0, 1, 2, 1, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 13, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 14, 16, 0, 19, 0, 1, 0, 2, 3, 3, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 14, 5, 6, 15, 16, 0, 19, 0, 1, 0, 2, 3, 4, 3, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 16, 7, 17, 18, 0, 1, 0, 2, 3, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 17, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 18, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 19, 16, 0, 18, 0, 1, 0, 2, 3, 0, 4, 8, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 20, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)

theorem nd15 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0), (3, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 7 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 6, 7, 0, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 1, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 6, 7, 2, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 3, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 6, 7, 4, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 5, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 6, 7, 6, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact nd14 hM hE2
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 10, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 11, 19, 0, 1, 1, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 12, 19, 0, 1, 2, 1, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 13, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 14, 19, 0, 1, 0, 2, 3, 3, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 14, 5, 6, 7, 16, 15, 19, 0, 1, 0, 2, 3, 4, 3, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 6, 7, 16, 0, 10, 1, 2, 0, 3, 4, 0, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 18, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 19, 18, 0, 1, 0, 2, 3, 0, 4, 8, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 20, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)

theorem nd16 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0), (3, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 7 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 0, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 1, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 2, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 3, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 4, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 5, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 6, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 10, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 11, 19, 0, 1, 1, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 12, 19, 0, 1, 2, 1, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 13, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 14, 19, 0, 1, 0, 2, 3, 3, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 14, 5, 6, 7, 16, 15, 19, 0, 1, 0, 2, 3, 4, 3, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 16, 0, 10, 1, 2, 0, 3, 4, 0, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 18, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 19, 18, 0, 1, 0, 2, 3, 0, 4, 8, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 20, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)

theorem nd17 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 0)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 3 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact nd3 hM hE2
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 1, 6, 0, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact nd5 hM hE2
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 6, 5, 7, 16, 17, 18, 0, 1, 0, 2, 3, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact nd6 hM hE2
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 8, 6, 0, 16, 17, 18, 0, 1, 0, 2, 3, 0, 4, 7, 9, 10, 0, 10]) (by decide +kernel)
  · exact nd15 hM hE2
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 10, 6, 0, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 11, 6, 0, 16, 0, 19, 0, 1, 1, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 12, 6, 0, 16, 0, 19, 0, 1, 2, 1, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 13, 6, 0, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 14, 6, 0, 16, 0, 19, 0, 1, 0, 2, 3, 3, 4, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 14, 15, 6, 0, 16, 0, 19, 0, 1, 0, 2, 3, 4, 3, 8, 9, 0, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 16, 6, 0, 7, 17, 18, 0, 1, 0, 2, 3, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact nd16 hM hE2
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 18, 6, 0, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 19, 6, 0, 16, 0, 18, 0, 1, 0, 2, 3, 0, 4, 8, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 20, 6, 0, 16, 0, 19, 0, 1, 0, 2, 3, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)

theorem nd18 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 2), (3, 2)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 13 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 0, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 1, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 2, 5, 6, 7, 8, 18, 2, 0, 1, 0, 4, 0, 3, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 2, 0, 6, 7, 8, 18, 2, 0, 1, 0, 5, 0, 3, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 5, 7, 16, 17, 18, 2, 0, 1, 0, 6, 0, 4, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 2, 0, 0, 0, 8, 18, 2, 0, 1, 0, 7, 0, 3, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 17, 18, 2, 0, 1, 0, 8, 0, 4, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 2, 0, 0, 0, 0, 0, 10, 1, 2, 0, 9, 3, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 10, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 11, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 1, 12, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 2, 5, 6, 7, 8, 18, 2, 0, 1, 0, 14, 4, 3, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 2, 5, 6, 7, 8, 18, 2, 0, 1, 0, 15, 3, 4, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 7, 17, 18, 2, 0, 1, 0, 16, 0, 4, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 2, 0, 0, 0, 0, 0, 10, 1, 2, 0, 17, 3, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 18, 0, 4, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 18, 2, 0, 1, 0, 19, 0, 4, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 20, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd19 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 2), (3, 7)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 5 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 0, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 1, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 7, 5, 2, 0, 8, 18, 2, 0, 1, 0, 3, 0, 4, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 3, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 7, 5, 4, 0, 8, 18, 2, 0, 1, 0, 3, 0, 4, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 8, 16, 17, 18, 2, 0, 1, 0, 3, 0, 4, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 7, 5, 9, 0, 8, 18, 2, 0, 1, 0, 3, 0, 4, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 10, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 11, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 12, 16, 0, 19, 2, 0, 1, 1, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 13, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 14, 16, 0, 19, 2, 0, 1, 0, 3, 3, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 7, 5, 15, 0, 8, 18, 2, 0, 1, 0, 3, 0, 4, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 16, 7, 17, 18, 2, 0, 1, 0, 3, 0, 4, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 7, 5, 17, 0, 8, 18, 2, 0, 1, 0, 3, 0, 4, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 18, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 19, 16, 0, 18, 2, 0, 1, 0, 3, 0, 4, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 20, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd20 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 2), (3, 9), (7, 9), (5, 9), (12, 17), (13, 9), (17, 20), (1, 3), (10, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 19 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 1, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 2, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 3, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 4, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 5, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 6, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 7, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 8, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 11, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 1, 0, 3, 0, 0, 9, 19, 12, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 2, 3, 0, 0, 9, 19, 13, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 14, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 3, 0, 9, 19, 15, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 7, 9, 19, 16, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 10, 0, 1, 0, 0, 3, 0, 0, 8, 0, 17, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 18, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 20, 0]) (by decide +kernel)

theorem nd21 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 2), (3, 9), (7, 9), (5, 9), (12, 17), (13, 9), (17, 20), (1, 3)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 10 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 9, 19, 20, 2, 1, 0, 3, 0, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 0, 7, 0, 8, 19, 20, 3, 1, 0, 9, 0, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 9, 5, 6, 7, 8, 18, 2, 4, 0, 0, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 9, 0, 6, 7, 8, 18, 2, 5, 0, 0, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 0, 5, 9, 7, 8, 18, 2, 6, 0, 0, 0, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 0, 5, 9, 0, 8, 18, 2, 7, 0, 0, 0, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 0, 6, 0, 16, 17, 18, 2, 8, 0, 0, 0, 0, 4, 7, 9, 10, 0, 10]) (by decide +kernel)
  · exact nd20 hM hE2
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 9, 19, 20, 11, 2, 1, 3, 0, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 20, 12, 1, 17, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 3, 15, 5, 6, 7, 16, 9, 19, 20, 13, 1, 0, 2, 0, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 9, 5, 6, 7, 8, 18, 2, 14, 0, 0, 0, 4, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 14, 9, 5, 6, 7, 8, 18, 2, 15, 0, 0, 0, 3, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 0, 6, 0, 7, 17, 18, 2, 16, 0, 0, 0, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 20, 17, 1, 0, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 0, 6, 0, 16, 0, 19, 2, 18, 0, 0, 0, 0, 4, 8, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 0, 6, 0, 16, 0, 18, 2, 19, 0, 0, 0, 0, 4, 8, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 0, 6, 0, 16, 0, 19, 2, 20, 0, 0, 0, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)

theorem nd22 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 2), (3, 9), (7, 9), (5, 9), (12, 17), (13, 9), (17, 20), (1, 9), (10, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 19 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 1, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 2, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 3, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 4, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 5, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 6, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 7, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 8, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 11, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 1, 0, 3, 0, 0, 9, 19, 12, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 2, 3, 0, 0, 9, 19, 13, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 14, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 3, 0, 9, 19, 15, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 7, 9, 19, 16, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 10, 0, 1, 0, 0, 3, 0, 0, 8, 0, 17, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 18, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 20, 0]) (by decide +kernel)

theorem nd23 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 2), (3, 9), (7, 9), (5, 9), (12, 17), (13, 9), (17, 20), (1, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 10 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 9, 19, 20, 2, 1, 0, 3, 0, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 0, 7, 0, 8, 19, 20, 3, 1, 0, 9, 0, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 9, 5, 6, 7, 8, 18, 2, 4, 0, 0, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 9, 0, 6, 7, 8, 18, 2, 5, 0, 0, 0, 0, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 0, 5, 9, 7, 8, 18, 2, 6, 0, 0, 0, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 0, 5, 9, 0, 8, 18, 2, 7, 0, 0, 0, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 0, 6, 0, 16, 17, 18, 2, 8, 0, 0, 0, 0, 4, 7, 9, 10, 0, 10]) (by decide +kernel)
  · exact nd22 hM hE2
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 9, 19, 20, 11, 2, 1, 3, 0, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 20, 12, 1, 17, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 9, 0, 5, 0, 7, 0, 8, 19, 20, 13, 1, 0, 3, 0, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 9, 5, 6, 7, 8, 18, 2, 14, 0, 0, 0, 4, 3, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 14, 9, 5, 6, 7, 8, 18, 2, 15, 0, 0, 0, 3, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 0, 6, 0, 7, 17, 18, 2, 16, 0, 0, 0, 0, 4, 8, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 20, 17, 1, 0, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 0, 6, 0, 16, 0, 19, 2, 18, 0, 0, 0, 0, 4, 8, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 0, 6, 0, 16, 0, 18, 2, 19, 0, 0, 0, 0, 4, 8, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 15, 0, 6, 0, 16, 0, 19, 2, 20, 0, 0, 0, 0, 4, 8, 9, 0, 9, 10]) (by decide +kernel)

theorem nd24 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 2), (3, 9), (7, 9), (5, 9), (12, 17), (13, 9), (17, 20)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 1 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 0, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 0, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact nd21 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 4, 15, 9, 5, 6, 7, 8, 18, 2, 0, 1, 0, 0, 0, 3, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 5, 15, 9, 0, 6, 7, 8, 18, 2, 0, 1, 0, 0, 0, 3, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 6, 15, 0, 5, 9, 7, 8, 18, 2, 0, 1, 0, 0, 0, 4, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 7, 15, 0, 5, 9, 0, 8, 18, 2, 0, 1, 0, 0, 0, 4, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 8, 15, 0, 6, 0, 16, 17, 18, 2, 0, 1, 0, 0, 0, 4, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd23 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 10, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 0, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 11, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 0, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 12, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 1, 0, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 14, 15, 9, 5, 6, 7, 8, 18, 2, 0, 1, 0, 0, 4, 3, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 15, 14, 9, 5, 6, 7, 8, 18, 2, 0, 1, 0, 0, 3, 4, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 16, 15, 0, 6, 0, 7, 17, 18, 2, 0, 1, 0, 0, 0, 4, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 17, 14, 4, 5, 6, 7, 9, 19, 20, 1, 2, 0, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 18, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 0, 0, 4, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 19, 15, 0, 6, 0, 16, 0, 18, 2, 0, 1, 0, 0, 0, 4, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 20, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 0, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd25 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 2), (3, 9), (7, 9), (5, 9), (12, 17), (13, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 17 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 4, 5, 6, 7, 8, 18, 10, 1, 0, 17, 0, 3, 0, 0, 0, 9, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 0, 2, 0, 3, 4, 0, 8, 1, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 9, 16, 17, 0, 10, 0, 1, 0, 3, 0, 4, 7, 2, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 17, 18, 10, 0, 1, 0, 0, 4, 0, 8, 3, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 9, 16, 17, 0, 10, 0, 1, 0, 0, 3, 0, 7, 4, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 6, 7, 16, 17, 18, 10, 0, 1, 0, 0, 3, 0, 8, 5, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 9, 16, 17, 0, 10, 0, 1, 0, 0, 3, 0, 7, 6, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 17, 18, 10, 0, 1, 0, 0, 3, 0, 8, 7, 9, 0, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 20, 1, 2, 0, 3, 4, 0, 8, 10, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 2, 14, 4, 5, 6, 7, 8, 18, 10, 1, 12, 17, 0, 3, 0, 0, 11, 9, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 0, 1, 17, 0, 3, 0, 0, 12, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 17, 18, 10, 0, 1, 0, 3, 4, 0, 8, 13, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 6, 9, 16, 17, 0, 10, 0, 1, 0, 3, 15, 4, 7, 14, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 9, 16, 17, 0, 10, 0, 1, 0, 0, 3, 4, 7, 15, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 9, 0, 17, 0, 10, 0, 1, 0, 0, 3, 0, 7, 16, 0, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 19, 20, 1, 2, 0, 3, 4, 0, 8, 18, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 20, 1, 2, 0, 3, 4, 0, 8, 19, 9, 10, 0]) (by decide +kernel)
  · exact nd24 hM hE2

theorem nd26 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 2), (3, 9), (7, 9), (5, 9), (12, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 13 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 0, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 1, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 9, 5, 6, 7, 8, 18, 2, 0, 1, 0, 4, 0, 3, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 9, 0, 6, 7, 8, 18, 2, 0, 1, 0, 5, 0, 3, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 5, 9, 7, 8, 18, 2, 0, 1, 0, 6, 0, 4, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 5, 9, 0, 8, 18, 2, 0, 1, 0, 7, 0, 4, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 17, 18, 2, 0, 1, 0, 8, 0, 4, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd25 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 10, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 11, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 1, 12, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 9, 5, 6, 7, 8, 18, 2, 0, 1, 0, 14, 4, 3, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 6, 7, 8, 18, 2, 0, 1, 0, 15, 3, 4, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 7, 17, 18, 2, 0, 1, 0, 16, 0, 4, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 9, 19, 20, 1, 2, 0, 17, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 18, 0, 4, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 18, 2, 0, 1, 0, 19, 0, 4, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 20, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd27 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 2), (3, 9), (7, 9), (5, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 12 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 0, 15, 0, 6, 0, 16, 0, 19, 2, 0, 12, 0, 0, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 9, 19, 20, 1, 12, 3, 2, 0, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 15, 9, 5, 6, 7, 8, 18, 2, 0, 12, 4, 0, 0, 3, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 15, 9, 0, 6, 7, 8, 18, 2, 0, 12, 5, 0, 0, 3, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 15, 0, 5, 9, 7, 8, 18, 2, 0, 12, 6, 0, 0, 4, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 15, 0, 5, 9, 0, 8, 18, 2, 0, 12, 7, 0, 0, 4, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 15, 0, 6, 0, 16, 17, 18, 2, 0, 12, 8, 0, 0, 4, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 0, 7, 0, 8, 19, 20, 1, 12, 9, 3, 0, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 15, 0, 6, 0, 16, 0, 19, 2, 0, 12, 10, 0, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 15, 0, 6, 0, 16, 0, 19, 2, 0, 12, 11, 0, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 15, 5, 6, 7, 16, 9, 19, 20, 1, 12, 13, 3, 0, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 15, 9, 5, 6, 7, 8, 18, 2, 0, 12, 14, 0, 4, 3, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 14, 9, 5, 6, 7, 8, 18, 2, 0, 12, 15, 0, 3, 4, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 15, 0, 6, 0, 7, 17, 18, 2, 0, 12, 16, 0, 0, 4, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd26 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 0, 15, 0, 6, 0, 16, 0, 19, 2, 0, 12, 18, 0, 0, 4, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 15, 0, 6, 0, 16, 0, 18, 2, 0, 12, 19, 0, 0, 4, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 15, 0, 6, 0, 16, 0, 19, 2, 0, 12, 20, 0, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd28 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 2), (3, 9), (7, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 5 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 0, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 1, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 2, 0, 0, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 3, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 4, 0, 0, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 8, 16, 17, 18, 2, 0, 1, 0, 3, 0, 4, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd27 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 10, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 11, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 12, 16, 0, 19, 2, 0, 1, 1, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 13, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 14, 16, 0, 19, 2, 0, 1, 0, 3, 3, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 15, 16, 0, 19, 2, 0, 1, 0, 3, 4, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 16, 7, 17, 18, 2, 0, 1, 0, 3, 0, 4, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 17, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 18, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 19, 16, 0, 18, 2, 0, 1, 0, 3, 0, 4, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 20, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd29 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 2), (3, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 7 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 1, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 6, 7, 2, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 3, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 6, 7, 4, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 5, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 6, 7, 6, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact nd28 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 10, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 11, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 12, 19, 2, 0, 1, 1, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 13, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 14, 19, 2, 0, 1, 0, 3, 3, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 15, 19, 2, 0, 1, 0, 3, 4, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 6, 7, 16, 0, 10, 1, 2, 0, 3, 4, 0, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 18, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 19, 18, 2, 0, 1, 0, 3, 0, 4, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 20, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd30 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 2), (3, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 7 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 1, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 2, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 3, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 4, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 5, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 6, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 10, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 11, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 12, 19, 2, 0, 1, 1, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 13, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 14, 19, 2, 0, 1, 0, 3, 3, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 15, 19, 2, 0, 1, 0, 3, 4, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 16, 0, 10, 1, 2, 0, 3, 4, 0, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 18, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 19, 18, 2, 0, 1, 0, 3, 0, 4, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 20, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd31 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 2)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 3 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 6, 0, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 1, 6, 0, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact nd18 hM hE2
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 6, 5, 7, 16, 17, 18, 2, 0, 1, 0, 3, 0, 4, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd19 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 8, 6, 0, 16, 17, 18, 2, 0, 1, 0, 3, 0, 4, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd29 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 10, 6, 0, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 11, 6, 0, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 12, 6, 0, 16, 0, 19, 2, 0, 1, 1, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 13, 6, 0, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 14, 6, 0, 16, 0, 19, 2, 0, 1, 0, 3, 3, 4, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 15, 6, 0, 16, 0, 19, 2, 0, 1, 0, 3, 4, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 16, 6, 0, 7, 17, 18, 2, 0, 1, 0, 3, 0, 4, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd30 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 18, 6, 0, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 19, 6, 0, 16, 0, 18, 2, 0, 1, 0, 3, 0, 4, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 20, 6, 0, 16, 0, 19, 2, 0, 1, 0, 3, 0, 4, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd32 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 4), (3, 7)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 5 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 1, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 2, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 3, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 7, 5, 4, 0, 8, 18, 4, 0, 1, 0, 0, 3, 0, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 8, 16, 17, 18, 4, 0, 1, 0, 0, 3, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 7, 5, 9, 0, 8, 18, 4, 0, 1, 0, 0, 3, 0, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 10, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 11, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 12, 16, 0, 19, 4, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 13, 16, 0, 19, 4, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 14, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 15, 16, 0, 19, 4, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 16, 7, 17, 18, 4, 0, 1, 0, 0, 3, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 7, 5, 17, 0, 8, 18, 4, 0, 1, 0, 0, 3, 0, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 18, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 19, 16, 0, 18, 4, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 20, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd33 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 4), (3, 9), (7, 9), (5, 9), (13, 9), (15, 17), (12, 17), (16, 10)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 19 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 18, 4, 1, 2, 0, 9, 3, 0, 10, 9, 19, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 19, 0, 0, 2, 0, 3, 4, 0, 10, 8, 0, 1, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 18, 4, 1, 2, 0, 9, 3, 0, 10, 9, 19, 2, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 18, 4, 1, 2, 0, 9, 3, 0, 10, 9, 19, 3, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 10, 1, 2, 0, 9, 3, 0, 0, 9, 19, 4, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 18, 4, 1, 2, 0, 9, 3, 0, 10, 9, 19, 5, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 10, 1, 2, 0, 9, 3, 0, 0, 9, 19, 6, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 18, 4, 1, 2, 0, 9, 3, 0, 10, 9, 19, 7, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 18, 4, 1, 2, 0, 9, 3, 0, 10, 9, 19, 8, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 18, 4, 1, 2, 0, 9, 3, 0, 10, 9, 19, 11, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 18, 4, 1, 2, 2, 9, 3, 0, 10, 9, 19, 12, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 19, 0, 0, 1, 0, 3, 4, 0, 10, 8, 0, 13, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 18, 4, 1, 2, 0, 9, 3, 0, 10, 9, 19, 14, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 18, 4, 1, 2, 0, 9, 3, 3, 10, 9, 19, 15, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 10, 1, 2, 0, 9, 3, 0, 7, 9, 19, 16, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 10, 0, 1, 0, 0, 3, 0, 0, 8, 0, 17, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 18, 4, 1, 2, 0, 9, 3, 0, 10, 9, 19, 18, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 18, 4, 1, 2, 0, 9, 3, 0, 10, 9, 19, 20, 0]) (by decide +kernel)

theorem nd34 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 4), (3, 9), (7, 9), (5, 9), (13, 9), (15, 17), (12, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 16 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 5, 6, 7, 16, 8, 18, 4, 1, 0, 17, 0, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 18, 4, 0, 2, 0, 9, 3, 0, 1, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 8, 18, 4, 0, 1, 0, 3, 0, 4, 2, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 16, 0, 0, 10, 1, 2, 0, 9, 3, 0, 3, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 18, 4, 0, 1, 0, 0, 3, 0, 4, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 16, 0, 0, 10, 1, 2, 0, 9, 3, 0, 5, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 18, 4, 0, 1, 0, 0, 3, 0, 6, 9, 10, 0, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 18, 4, 0, 1, 0, 0, 3, 0, 9, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd33 hM hE2
  · exact leaf_sound hM hE2 (F := [0, 2, 14, 5, 6, 7, 16, 8, 18, 4, 1, 12, 17, 0, 3, 0, 11, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 18, 4, 0, 1, 17, 0, 3, 0, 12, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 18, 4, 0, 1, 0, 9, 3, 0, 13, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 15, 5, 6, 7, 16, 8, 18, 4, 0, 1, 0, 0, 4, 3, 14, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 18, 4, 0, 1, 0, 0, 3, 4, 15, 9, 10, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 18, 4, 0, 1, 0, 0, 3, 0, 17, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 19, 4, 0, 1, 0, 0, 3, 0, 18, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 18, 4, 0, 1, 0, 0, 3, 0, 19, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 16, 0, 0, 10, 1, 2, 0, 9, 3, 0, 20, 9, 0, 0, 0]) (by decide +kernel)

theorem nd35 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 4), (3, 9), (7, 9), (5, 9), (13, 9), (15, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 12 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 6, 0, 16, 0, 19, 4, 0, 12, 0, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 4, 5, 6, 7, 9, 19, 20, 1, 12, 3, 2, 0, 17, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 5, 6, 7, 9, 19, 20, 1, 12, 4, 2, 0, 17, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 4, 6, 7, 16, 9, 19, 20, 1, 12, 5, 3, 0, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 5, 9, 7, 8, 18, 4, 0, 12, 6, 0, 0, 0, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 5, 9, 0, 8, 18, 4, 0, 12, 7, 0, 0, 0, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 6, 0, 16, 17, 18, 4, 0, 12, 8, 0, 0, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 0, 7, 0, 8, 19, 20, 1, 12, 9, 3, 0, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 6, 0, 16, 0, 19, 4, 0, 12, 10, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 6, 0, 16, 0, 19, 4, 0, 12, 11, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 15, 4, 5, 6, 7, 9, 19, 20, 1, 12, 13, 3, 0, 17, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 4, 5, 6, 7, 9, 19, 20, 1, 12, 14, 2, 3, 17, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 9, 19, 20, 1, 12, 15, 2, 4, 3, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 6, 0, 7, 17, 18, 4, 0, 12, 16, 0, 0, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd34 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 6, 0, 16, 0, 19, 4, 0, 12, 18, 0, 0, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 6, 0, 16, 0, 18, 4, 0, 12, 19, 0, 0, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 6, 0, 16, 0, 19, 4, 0, 12, 20, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd36 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 4), (3, 9), (7, 9), (5, 9), (13, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 15 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 15, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 15, 1, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 15, 2, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 6, 7, 16, 9, 19, 20, 1, 2, 0, 3, 15, 5, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 5, 9, 7, 8, 18, 4, 0, 1, 0, 0, 15, 6, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 5, 9, 0, 8, 18, 4, 0, 1, 0, 0, 15, 7, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 6, 0, 16, 17, 18, 4, 0, 1, 0, 0, 15, 8, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 0, 7, 0, 8, 19, 20, 1, 2, 0, 3, 15, 9, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 15, 10, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 15, 11, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 6, 0, 16, 0, 19, 4, 0, 1, 1, 0, 15, 12, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 6, 0, 16, 0, 19, 4, 0, 1, 0, 2, 15, 13, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 15, 14, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 6, 0, 7, 17, 18, 4, 0, 1, 0, 0, 15, 16, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd35 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 15, 18, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 6, 0, 16, 0, 18, 4, 0, 1, 0, 0, 15, 19, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 15, 20, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd37 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 4), (3, 9), (7, 9), (5, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 13 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 6, 0, 16, 0, 19, 4, 0, 1, 0, 1, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 9, 19, 20, 1, 2, 0, 4, 3, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 0, 7, 0, 8, 19, 20, 1, 2, 0, 5, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 5, 9, 7, 8, 18, 4, 0, 1, 0, 6, 0, 0, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 5, 9, 0, 8, 18, 4, 0, 1, 0, 7, 0, 0, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 6, 0, 16, 17, 18, 4, 0, 1, 0, 8, 0, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd36 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 6, 0, 16, 0, 19, 4, 0, 1, 0, 10, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 6, 0, 16, 0, 19, 4, 0, 1, 0, 11, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 6, 0, 16, 0, 19, 4, 0, 1, 1, 12, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 9, 19, 20, 1, 2, 0, 14, 4, 3, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 9, 19, 20, 1, 2, 0, 15, 3, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 6, 0, 7, 17, 18, 4, 0, 1, 0, 16, 0, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 9, 19, 20, 1, 2, 0, 17, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 6, 0, 16, 0, 19, 4, 0, 1, 0, 18, 0, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 6, 0, 16, 0, 18, 4, 0, 1, 0, 19, 0, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 6, 0, 16, 0, 19, 4, 0, 1, 0, 20, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd38 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 4), (3, 9), (7, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 5 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 1, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 2, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 3, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 4, 0, 0, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 8, 16, 17, 18, 4, 0, 1, 0, 0, 3, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd37 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 10, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 11, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 12, 16, 0, 19, 4, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 13, 16, 0, 19, 4, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 14, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 15, 16, 0, 19, 4, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 16, 7, 17, 18, 4, 0, 1, 0, 0, 3, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 17, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 18, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 19, 16, 0, 18, 4, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 20, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd39 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 4), (3, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 7 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 1, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 2, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 3, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 6, 7, 4, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 5, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 6, 7, 6, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact nd38 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 10, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 11, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 12, 19, 4, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 13, 19, 4, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 14, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 15, 19, 4, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 6, 7, 16, 0, 10, 1, 2, 0, 3, 4, 0, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 18, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 19, 18, 4, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 20, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd40 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 4), (3, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 7 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 1, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 2, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 3, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 4, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 5, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 6, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 10, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 11, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 12, 19, 4, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 13, 19, 4, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 14, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 15, 19, 4, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 16, 0, 10, 1, 2, 0, 3, 4, 0, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 18, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 19, 18, 4, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 20, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd41 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 4)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 3 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 1, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 2, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 6, 5, 7, 16, 17, 18, 4, 0, 1, 0, 0, 3, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd32 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 8, 6, 0, 16, 17, 18, 4, 0, 1, 0, 0, 3, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd39 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 10, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 11, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 12, 6, 0, 16, 0, 19, 4, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 13, 6, 0, 16, 0, 19, 4, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 14, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 15, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 16, 6, 0, 7, 17, 18, 4, 0, 1, 0, 0, 3, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd40 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 18, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 19, 6, 0, 16, 0, 18, 4, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 20, 6, 0, 16, 0, 19, 4, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd42 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 6), (4, 7), (16, 10)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 19 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 7, 6, 16, 8, 18, 6, 1, 2, 0, 3, 4, 0, 10, 9, 19, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 19, 0, 0, 2, 0, 3, 4, 0, 10, 8, 0, 1, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 7, 6, 16, 8, 18, 6, 1, 2, 0, 3, 4, 0, 10, 9, 19, 2, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 19, 0, 0, 1, 0, 0, 4, 0, 10, 8, 0, 3, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 7, 6, 16, 8, 18, 6, 1, 2, 0, 3, 4, 0, 10, 9, 19, 4, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 6, 7, 16, 8, 19, 0, 0, 1, 0, 0, 3, 0, 10, 8, 0, 5, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 1, 2, 0, 3, 4, 0, 8, 9, 19, 6, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 7, 6, 16, 8, 18, 6, 1, 2, 0, 3, 4, 0, 10, 9, 19, 7, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 7, 6, 16, 8, 18, 6, 1, 2, 0, 3, 4, 0, 10, 9, 19, 8, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 7, 6, 16, 8, 18, 6, 1, 2, 0, 3, 4, 0, 10, 9, 19, 11, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 7, 6, 16, 8, 18, 6, 1, 2, 2, 3, 4, 0, 10, 9, 19, 12, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 19, 0, 0, 1, 0, 3, 4, 0, 10, 8, 0, 13, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 7, 6, 16, 8, 18, 6, 1, 2, 0, 3, 4, 0, 10, 9, 19, 14, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 7, 6, 16, 8, 18, 6, 1, 2, 0, 3, 4, 4, 10, 9, 19, 15, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 1, 2, 0, 3, 4, 0, 8, 9, 19, 16, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 19, 0, 0, 1, 0, 0, 3, 0, 10, 8, 0, 17, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 7, 6, 16, 8, 18, 6, 1, 2, 0, 3, 4, 0, 10, 9, 19, 18, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 7, 6, 16, 8, 18, 6, 1, 2, 0, 3, 4, 0, 10, 9, 19, 20, 0]) (by decide +kernel)

theorem nd43 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 6), (4, 7)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 16 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 8, 18, 6, 1, 0, 2, 3, 0, 4, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 7, 6, 16, 8, 18, 6, 0, 2, 0, 3, 4, 0, 1, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 8, 18, 6, 0, 1, 0, 3, 0, 4, 2, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 7, 6, 16, 8, 18, 6, 0, 1, 0, 0, 4, 0, 3, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 18, 6, 0, 1, 0, 0, 3, 0, 4, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 7, 6, 16, 8, 18, 6, 0, 1, 0, 0, 3, 0, 5, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 8, 18, 6, 0, 1, 0, 0, 3, 0, 6, 9, 10, 0, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 8, 18, 6, 0, 1, 0, 0, 3, 0, 9, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd42 hM hE2
  · exact leaf_sound hM hE2 (F := [0, 13, 15, 5, 6, 7, 16, 8, 18, 6, 1, 12, 2, 3, 0, 4, 11, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 8, 18, 6, 0, 1, 2, 3, 0, 4, 12, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 7, 6, 16, 8, 18, 6, 0, 1, 0, 3, 4, 0, 13, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 6, 7, 16, 8, 18, 6, 0, 1, 0, 3, 15, 4, 14, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 18, 6, 0, 1, 0, 0, 3, 4, 15, 9, 10, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 8, 18, 6, 0, 1, 0, 0, 3, 0, 17, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 8, 19, 6, 0, 1, 0, 0, 3, 0, 18, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 8, 18, 6, 0, 1, 0, 0, 3, 0, 19, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 0, 10, 1, 2, 0, 3, 4, 0, 20, 9, 0, 0, 0]) (by decide +kernel)

theorem nd44 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 6), (4, 17), (5, 9), (3, 9), (7, 9), (13, 9), (15, 17), (12, 17), (16, 10)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 19 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 16, 8, 18, 6, 1, 2, 0, 9, 3, 0, 10, 9, 19, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 19, 0, 0, 2, 0, 3, 4, 0, 10, 8, 0, 1, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 16, 8, 18, 6, 1, 2, 0, 9, 3, 0, 10, 9, 19, 2, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 16, 8, 18, 6, 1, 2, 0, 9, 3, 0, 10, 9, 19, 3, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 16, 8, 18, 6, 1, 2, 0, 9, 3, 0, 10, 9, 19, 4, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 16, 8, 18, 6, 1, 2, 0, 9, 3, 0, 10, 9, 19, 5, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 10, 1, 2, 0, 9, 3, 0, 0, 9, 19, 6, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 16, 8, 18, 6, 1, 2, 0, 9, 3, 0, 10, 9, 19, 7, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 16, 8, 18, 6, 1, 2, 0, 9, 3, 0, 10, 9, 19, 8, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 16, 8, 18, 6, 1, 2, 0, 9, 3, 0, 10, 9, 19, 11, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 16, 8, 18, 6, 1, 2, 2, 9, 3, 0, 10, 9, 19, 12, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 19, 0, 0, 1, 0, 3, 4, 0, 10, 8, 0, 13, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 16, 8, 18, 6, 1, 2, 0, 9, 3, 0, 10, 9, 19, 14, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 16, 8, 18, 6, 1, 2, 0, 9, 3, 3, 10, 9, 19, 15, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 10, 1, 2, 0, 9, 3, 0, 7, 9, 19, 16, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 10, 0, 1, 0, 0, 3, 0, 0, 8, 0, 17, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 16, 8, 18, 6, 1, 2, 0, 9, 3, 0, 10, 9, 19, 18, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 16, 8, 18, 6, 1, 2, 0, 9, 3, 0, 10, 9, 19, 20, 0]) (by decide +kernel)

theorem nd45 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 6), (4, 17), (5, 9), (3, 9), (7, 9), (13, 9), (15, 17), (12, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 16 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 4, 5, 7, 16, 8, 18, 6, 1, 0, 17, 0, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 16, 8, 18, 6, 0, 2, 0, 9, 3, 0, 1, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 4, 5, 7, 16, 8, 18, 6, 0, 1, 0, 3, 0, 17, 2, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 9, 5, 7, 16, 8, 18, 6, 0, 1, 0, 0, 4, 0, 3, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 18, 6, 0, 1, 0, 0, 3, 0, 4, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 16, 0, 0, 10, 1, 2, 0, 9, 3, 0, 5, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 8, 18, 6, 0, 1, 0, 0, 3, 0, 6, 9, 10, 0, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 8, 18, 6, 0, 1, 0, 0, 3, 0, 9, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd44 hM hE2
  · exact leaf_sound hM hE2 (F := [0, 2, 14, 4, 5, 7, 16, 8, 18, 6, 1, 12, 17, 0, 3, 0, 11, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 8, 18, 6, 0, 1, 17, 0, 3, 0, 12, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 8, 18, 6, 0, 1, 0, 9, 3, 0, 13, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 4, 5, 7, 16, 8, 18, 6, 0, 1, 0, 3, 15, 17, 14, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 8, 18, 6, 0, 1, 0, 0, 3, 17, 15, 9, 10, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 8, 18, 6, 0, 1, 0, 0, 3, 0, 17, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 8, 19, 6, 0, 1, 0, 0, 3, 0, 18, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 8, 18, 6, 0, 1, 0, 0, 3, 0, 19, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 16, 0, 0, 10, 1, 2, 0, 9, 3, 0, 20, 9, 0, 0, 0]) (by decide +kernel)

theorem nd46 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 6), (4, 17), (5, 9), (3, 9), (7, 9), (13, 9), (15, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 12 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 16, 0, 19, 6, 0, 12, 0, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 4, 5, 6, 7, 9, 19, 20, 1, 12, 3, 2, 0, 17, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 5, 6, 7, 9, 19, 20, 1, 12, 4, 2, 0, 17, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 4, 17, 6, 7, 9, 19, 20, 1, 12, 5, 3, 0, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 4, 17, 0, 7, 9, 19, 20, 1, 12, 6, 3, 0, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 0, 6, 16, 9, 19, 20, 1, 12, 7, 3, 0, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 16, 17, 18, 6, 0, 12, 8, 0, 0, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 0, 7, 0, 8, 19, 20, 1, 12, 9, 3, 0, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 16, 0, 19, 6, 0, 12, 10, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 16, 0, 19, 6, 0, 12, 11, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 15, 4, 5, 6, 7, 9, 19, 20, 1, 12, 13, 3, 0, 17, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 4, 5, 6, 7, 9, 19, 20, 1, 12, 14, 2, 3, 17, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 17, 6, 7, 9, 19, 20, 1, 12, 15, 2, 4, 3, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 7, 17, 18, 6, 0, 12, 16, 0, 0, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd45 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 16, 0, 19, 6, 0, 12, 18, 0, 0, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 16, 0, 18, 6, 0, 12, 19, 0, 0, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 16, 0, 19, 6, 0, 12, 20, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd47 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 6), (4, 17), (5, 9), (3, 9), (7, 9), (13, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 15 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 15, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 15, 1, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 15, 2, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 17, 6, 7, 9, 19, 20, 1, 2, 0, 3, 15, 5, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 17, 0, 7, 9, 19, 20, 1, 2, 0, 3, 15, 6, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 0, 6, 16, 9, 19, 20, 1, 2, 0, 3, 15, 7, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 16, 17, 18, 6, 0, 1, 0, 0, 15, 8, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 0, 7, 0, 8, 19, 20, 1, 2, 0, 3, 15, 9, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 15, 10, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 15, 11, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 16, 0, 19, 6, 0, 1, 1, 0, 15, 12, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 16, 0, 19, 6, 0, 1, 0, 2, 15, 13, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 15, 14, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 7, 17, 18, 6, 0, 1, 0, 0, 15, 16, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd46 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 15, 18, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 16, 0, 18, 6, 0, 1, 0, 0, 15, 19, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 15, 20, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd48 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 6), (4, 17), (5, 9), (3, 9), (7, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 13 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 16, 0, 19, 6, 0, 1, 0, 1, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 17, 6, 7, 9, 19, 20, 1, 2, 0, 4, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 0, 7, 0, 8, 19, 20, 1, 2, 0, 5, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 16, 9, 19, 20, 1, 2, 0, 6, 3, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 9, 0, 8, 19, 20, 1, 2, 0, 7, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 16, 17, 18, 6, 0, 1, 0, 8, 0, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd47 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 16, 0, 19, 6, 0, 1, 0, 10, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 16, 0, 19, 6, 0, 1, 0, 11, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 16, 0, 19, 6, 0, 1, 1, 12, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 17, 6, 7, 9, 19, 20, 1, 2, 0, 14, 4, 3, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 17, 6, 7, 9, 19, 20, 1, 2, 0, 15, 3, 4, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 7, 17, 18, 6, 0, 1, 0, 16, 0, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 9, 19, 20, 1, 2, 0, 17, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 16, 0, 19, 6, 0, 1, 0, 18, 0, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 16, 0, 18, 6, 0, 1, 0, 19, 0, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 16, 0, 19, 6, 0, 1, 0, 20, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd49 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 6), (4, 17), (5, 9), (3, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 7 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 1, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 2, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 3, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 4, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 5, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 6, 7, 6, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact nd48 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 10, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 11, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 12, 19, 6, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 13, 19, 6, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 14, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 15, 19, 6, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 5, 6, 7, 16, 0, 10, 1, 2, 0, 3, 4, 0, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 18, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 19, 18, 6, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 20, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd50 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 6), (4, 17), (5, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 3 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 1, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 2, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 6, 5, 9, 16, 0, 19, 20, 1, 2, 0, 3, 4, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 7, 5, 9, 0, 8, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 8, 0, 0, 16, 17, 18, 6, 0, 1, 0, 0, 3, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd49 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 10, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 11, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 12, 0, 0, 16, 0, 19, 6, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 13, 0, 0, 16, 0, 19, 6, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 14, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 15, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 16, 0, 0, 7, 17, 18, 6, 0, 1, 0, 0, 3, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 9, 0, 0, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 18, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 19, 0, 0, 16, 0, 18, 6, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 20, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd51 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 6), (4, 17), (5, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 7 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 1, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 2, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 3, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 4, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 5, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 17, 7, 6, 0, 10, 1, 2, 0, 3, 4, 0, 0, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 17, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 10, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 11, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 12, 19, 6, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 13, 19, 6, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 14, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 15, 19, 6, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 17, 7, 16, 0, 10, 1, 2, 0, 3, 4, 0, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 18, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 19, 18, 6, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 20, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd52 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 6), (4, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 5 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 1, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 2, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 3, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 4, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 8, 16, 17, 18, 6, 0, 1, 0, 0, 3, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd50 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 10, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 11, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 12, 16, 0, 19, 6, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 13, 16, 0, 19, 6, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 14, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 15, 16, 0, 19, 6, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 16, 7, 17, 18, 6, 0, 1, 0, 0, 3, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd51 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 18, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 19, 16, 0, 18, 6, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 20, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd53 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 6)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 4 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 0, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 1, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 2, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 3, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact nd43 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 8, 0, 16, 17, 18, 6, 0, 1, 0, 0, 3, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 9, 7, 0, 8, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 10, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 11, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 12, 0, 16, 0, 19, 6, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 13, 0, 16, 0, 19, 6, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 14, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 15, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 16, 0, 7, 17, 18, 6, 0, 1, 0, 0, 3, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd52 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 18, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 19, 0, 16, 0, 18, 6, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 20, 0, 16, 0, 19, 6, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd54 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 8), (7, 9), (5, 9), (3, 9), (13, 9), (16, 17), (17, 20), (1, 3), (10, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 19 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 1, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 2, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 3, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 4, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 5, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 6, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 7, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 8, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 11, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 1, 0, 3, 0, 0, 9, 19, 12, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 2, 3, 0, 0, 9, 19, 13, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 14, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 3, 0, 9, 19, 15, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 7, 9, 19, 16, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 10, 0, 1, 0, 0, 3, 0, 0, 8, 0, 17, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 18, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 20, 0]) (by decide +kernel)

theorem nd55 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 8), (7, 9), (5, 9), (3, 9), (13, 9), (16, 17), (17, 20), (1, 3)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 10 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 9, 19, 20, 2, 1, 0, 3, 0, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 0, 7, 0, 8, 19, 20, 3, 1, 0, 9, 0, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 9, 19, 20, 4, 1, 0, 0, 3, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 9, 0, 7, 0, 8, 19, 20, 5, 1, 0, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 9, 19, 20, 6, 1, 0, 0, 3, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 9, 0, 8, 19, 20, 7, 1, 0, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 20, 8, 1, 0, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact nd54 hM hE2
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 9, 19, 20, 11, 2, 1, 3, 0, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 9, 19, 20, 12, 1, 2, 3, 0, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 3, 15, 5, 6, 7, 16, 9, 19, 20, 13, 1, 0, 2, 0, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 6, 7, 16, 9, 19, 20, 14, 1, 0, 3, 15, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 9, 19, 20, 15, 1, 0, 0, 3, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 20, 16, 1, 0, 0, 3, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 20, 17, 1, 0, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 0, 0, 0, 0, 0, 0, 19, 8, 18, 0, 0, 0, 0, 0, 0, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 0, 0, 0, 0, 0, 0, 18, 8, 19, 0, 0, 0, 0, 0, 0, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 0, 0, 0, 0, 0, 0, 19, 8, 20, 0, 0, 0, 0, 0, 0, 9, 0, 9, 10]) (by decide +kernel)

theorem nd56 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 8), (7, 9), (5, 9), (3, 9), (13, 9), (16, 17), (17, 20), (1, 9), (10, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 19 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 1, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 2, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 3, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 4, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 5, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 6, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 7, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 8, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 11, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 1, 0, 3, 0, 0, 9, 19, 12, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 2, 3, 0, 0, 9, 19, 13, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 14, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 3, 0, 9, 19, 15, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 7, 9, 19, 16, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 10, 0, 1, 0, 0, 3, 0, 0, 8, 0, 17, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 18, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 9, 1, 0, 0, 3, 0, 0, 9, 19, 20, 0]) (by decide +kernel)

theorem nd57 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 8), (7, 9), (5, 9), (3, 9), (13, 9), (16, 17), (17, 20), (1, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 10 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 9, 19, 20, 2, 1, 0, 3, 0, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 0, 7, 0, 8, 19, 20, 3, 1, 0, 9, 0, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 9, 19, 20, 4, 1, 0, 0, 3, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 9, 0, 7, 0, 8, 19, 20, 5, 1, 0, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 9, 19, 20, 6, 1, 0, 0, 3, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 9, 0, 8, 19, 20, 7, 1, 0, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 20, 8, 1, 0, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact nd56 hM hE2
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 9, 19, 20, 11, 2, 1, 3, 0, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 9, 19, 20, 12, 1, 2, 3, 0, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 9, 0, 5, 0, 7, 0, 8, 19, 20, 13, 1, 0, 3, 0, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 6, 7, 16, 9, 19, 20, 14, 1, 0, 3, 15, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 9, 19, 20, 15, 1, 0, 0, 3, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 20, 16, 1, 0, 0, 3, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 20, 17, 1, 0, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 0, 0, 0, 0, 0, 0, 19, 8, 18, 0, 0, 0, 0, 0, 0, 9, 10, 9, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 0, 0, 0, 0, 0, 0, 18, 8, 19, 0, 0, 0, 0, 0, 0, 9, 9, 10, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 0, 0, 0, 0, 0, 0, 0, 19, 8, 20, 0, 0, 0, 0, 0, 0, 9, 0, 9, 10]) (by decide +kernel)

theorem nd58 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 8), (7, 9), (5, 9), (3, 9), (13, 9), (16, 17), (17, 20)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 1 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 0, 0, 19, 8, 0, 1, 0, 0, 0, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact nd55 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 4, 14, 5, 6, 7, 16, 9, 19, 20, 1, 2, 0, 0, 3, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 5, 14, 9, 0, 7, 0, 8, 19, 20, 1, 2, 0, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 6, 14, 4, 5, 7, 16, 9, 19, 20, 1, 2, 0, 0, 3, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 7, 14, 4, 5, 9, 0, 8, 19, 20, 1, 2, 0, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 8, 14, 4, 5, 6, 7, 9, 19, 20, 1, 2, 0, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact nd57 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 10, 0, 0, 0, 0, 0, 0, 19, 8, 0, 1, 0, 0, 0, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 11, 0, 0, 0, 0, 0, 0, 19, 8, 0, 1, 0, 0, 0, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 12, 0, 0, 0, 0, 0, 0, 19, 8, 0, 1, 1, 0, 0, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 14, 15, 5, 6, 7, 16, 9, 19, 20, 1, 2, 0, 0, 4, 3, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 15, 14, 5, 6, 7, 16, 9, 19, 20, 1, 2, 0, 0, 3, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 16, 14, 4, 5, 6, 7, 9, 19, 20, 1, 2, 0, 0, 3, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 17, 14, 4, 5, 6, 7, 9, 19, 20, 1, 2, 0, 0, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 18, 0, 0, 0, 0, 0, 0, 19, 8, 0, 1, 0, 0, 0, 0, 0, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 19, 0, 0, 0, 0, 0, 0, 18, 8, 0, 1, 0, 0, 0, 0, 0, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 20, 0, 0, 0, 0, 0, 0, 19, 8, 0, 1, 0, 0, 0, 0, 0, 9, 0, 9, 0]) (by decide +kernel)

theorem nd59 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 8), (7, 9), (5, 9), (3, 9), (13, 9), (16, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 17 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [12, 13, 15, 5, 6, 7, 16, 8, 18, 10, 1, 0, 2, 3, 0, 4, 17, 0, 9, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 0, 2, 0, 3, 4, 0, 8, 1, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 8, 18, 10, 0, 1, 0, 3, 0, 4, 17, 2, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 17, 18, 10, 0, 1, 0, 0, 4, 0, 8, 3, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 18, 10, 0, 1, 0, 0, 3, 0, 17, 4, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 6, 7, 16, 17, 18, 10, 0, 1, 0, 0, 3, 0, 8, 5, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 8, 18, 10, 0, 1, 0, 0, 3, 0, 17, 6, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 17, 18, 10, 0, 1, 0, 0, 3, 0, 8, 7, 9, 0, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 20, 1, 2, 0, 3, 4, 0, 8, 10, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [0, 13, 15, 5, 6, 7, 16, 8, 18, 10, 1, 12, 2, 3, 0, 4, 17, 11, 9, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 8, 18, 10, 0, 1, 2, 3, 0, 4, 17, 12, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 17, 18, 10, 0, 1, 0, 3, 4, 0, 8, 13, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 6, 7, 16, 8, 18, 10, 0, 1, 0, 3, 15, 4, 17, 14, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 18, 10, 0, 1, 0, 0, 3, 4, 17, 15, 9, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 10, 0, 1, 0, 0, 3, 0, 17, 16, 9, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 19, 20, 1, 2, 0, 3, 4, 0, 8, 18, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 20, 1, 2, 0, 3, 4, 0, 8, 19, 9, 10, 0]) (by decide +kernel)
  · exact nd58 hM hE2

theorem nd60 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 8), (7, 9), (5, 9), (3, 9), (13, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 16 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 19, 8, 0, 1, 0, 0, 3, 0, 1, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 19, 8, 0, 1, 0, 0, 3, 0, 2, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 19, 8, 0, 1, 0, 0, 3, 0, 3, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 19, 8, 0, 1, 0, 0, 3, 0, 4, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 19, 8, 0, 1, 0, 0, 3, 0, 5, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 19, 8, 0, 1, 0, 0, 3, 0, 6, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 19, 20, 1, 2, 0, 3, 4, 0, 9, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 19, 8, 0, 1, 0, 0, 3, 0, 10, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 19, 8, 0, 1, 0, 0, 3, 0, 11, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 19, 8, 0, 1, 1, 0, 3, 0, 12, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 19, 8, 0, 1, 0, 2, 3, 0, 13, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 19, 8, 0, 1, 0, 0, 3, 0, 14, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 19, 8, 0, 1, 0, 0, 3, 3, 15, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact nd59 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 19, 8, 0, 1, 0, 0, 3, 0, 18, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 18, 8, 0, 1, 0, 0, 3, 0, 19, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 0, 19, 8, 0, 1, 0, 0, 3, 0, 20, 9, 0, 9, 0]) (by decide +kernel)

theorem nd61 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 8), (7, 9), (5, 9), (3, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 13 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 19, 8, 0, 1, 0, 0, 0, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 19, 8, 0, 1, 0, 1, 0, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 9, 19, 20, 1, 2, 0, 4, 3, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 0, 7, 0, 8, 19, 20, 1, 2, 0, 5, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 16, 9, 19, 20, 1, 2, 0, 6, 3, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 9, 0, 8, 19, 20, 1, 2, 0, 7, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 9, 19, 20, 1, 2, 0, 8, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact nd60 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 19, 8, 0, 1, 0, 10, 0, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 19, 8, 0, 1, 0, 11, 0, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 19, 8, 0, 1, 1, 12, 0, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 6, 7, 16, 9, 19, 20, 1, 2, 0, 14, 4, 3, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 9, 19, 20, 1, 2, 0, 15, 3, 4, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 9, 19, 20, 1, 2, 0, 16, 3, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 9, 19, 20, 1, 2, 0, 17, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 19, 8, 0, 1, 0, 18, 0, 0, 0, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 18, 8, 0, 1, 0, 19, 0, 0, 0, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 19, 8, 0, 1, 0, 20, 0, 0, 0, 9, 0, 9, 0]) (by decide +kernel)

theorem nd62 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 8), (7, 9), (5, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 3 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 1, 0, 0, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 2, 0, 0, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 6, 5, 7, 16, 9, 19, 20, 1, 2, 0, 3, 4, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 7, 5, 9, 0, 8, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 8, 5, 6, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact nd61 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 10, 0, 0, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 11, 0, 0, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 12, 0, 0, 0, 0, 19, 8, 0, 1, 1, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 13, 0, 0, 0, 0, 19, 8, 0, 1, 0, 2, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 14, 0, 0, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 15, 0, 0, 0, 0, 19, 8, 0, 1, 0, 0, 3, 3, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 16, 5, 6, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 18, 0, 0, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 19, 0, 0, 0, 0, 18, 8, 0, 1, 0, 0, 3, 0, 0, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 20, 0, 0, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)

theorem nd63 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 8), (7, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 5 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 0, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 1, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 2, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 3, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 4, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 8, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact nd62 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 10, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 11, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 12, 0, 0, 19, 8, 0, 1, 1, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 13, 0, 0, 19, 8, 0, 1, 0, 2, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 14, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 15, 0, 0, 19, 8, 0, 1, 0, 0, 3, 3, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 16, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 17, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 18, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 19, 0, 0, 18, 8, 0, 1, 0, 0, 3, 0, 0, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 20, 0, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)

theorem nd64 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 8)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 7 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 0, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 1, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 2, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 3, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 4, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 5, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 6, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact nd63 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 10, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 11, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 12, 19, 8, 0, 1, 1, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 13, 19, 8, 0, 1, 0, 2, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 14, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 15, 19, 8, 0, 1, 0, 0, 3, 3, 0, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 16, 19, 8, 0, 1, 0, 0, 3, 0, 7, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 18, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 19, 18, 8, 0, 1, 0, 0, 3, 0, 0, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 20, 19, 8, 0, 1, 0, 0, 3, 0, 0, 9, 0, 9, 0]) (by decide +kernel)

theorem nd65 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 16), (6, 17), (7, 9), (4, 17), (5, 9), (3, 9), (13, 9), (15, 17), (12, 17), (16, 10)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 19 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 16, 1, 2, 0, 9, 3, 0, 10, 9, 19, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 19, 0, 0, 2, 0, 3, 4, 0, 10, 8, 0, 1, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 16, 1, 2, 0, 9, 3, 0, 10, 9, 19, 2, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 16, 1, 2, 0, 9, 3, 0, 10, 9, 19, 3, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 16, 1, 2, 0, 9, 3, 0, 10, 9, 19, 4, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 16, 1, 2, 0, 9, 3, 0, 10, 9, 19, 5, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 16, 1, 2, 0, 9, 3, 0, 10, 9, 19, 6, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 16, 1, 2, 0, 9, 3, 0, 10, 9, 19, 7, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 16, 1, 2, 0, 9, 3, 0, 10, 9, 19, 8, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 16, 1, 2, 0, 9, 3, 0, 10, 9, 19, 11, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 16, 1, 2, 2, 9, 3, 0, 10, 9, 19, 12, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 19, 0, 0, 1, 0, 3, 4, 0, 10, 8, 0, 13, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 16, 1, 2, 0, 9, 3, 0, 10, 9, 19, 14, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 16, 1, 2, 0, 9, 3, 3, 10, 9, 19, 15, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 10, 1, 2, 0, 9, 3, 0, 7, 9, 19, 16, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 9, 19, 10, 0, 1, 0, 0, 3, 0, 0, 8, 0, 17, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 16, 1, 2, 0, 9, 3, 0, 10, 9, 19, 18, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 16, 1, 2, 0, 9, 3, 0, 10, 9, 19, 20, 0]) (by decide +kernel)

theorem nd66 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 16), (6, 17), (7, 9), (4, 17), (5, 9), (3, 9), (13, 9), (15, 17), (12, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 16 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 4, 5, 6, 7, 8, 18, 16, 1, 0, 17, 0, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 8, 18, 16, 0, 2, 0, 9, 3, 0, 1, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 4, 5, 6, 7, 8, 18, 16, 0, 1, 0, 3, 0, 17, 2, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 9, 5, 6, 7, 8, 18, 16, 0, 1, 0, 0, 4, 0, 3, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 17, 6, 7, 8, 18, 16, 0, 1, 0, 0, 3, 0, 4, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 6, 9, 7, 8, 18, 16, 0, 1, 0, 0, 3, 0, 5, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 8, 18, 16, 0, 1, 0, 0, 3, 0, 6, 9, 10, 0, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 16, 0, 1, 0, 0, 3, 0, 9, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd65 hM hE2
  · exact leaf_sound hM hE2 (F := [0, 2, 14, 4, 5, 6, 7, 8, 18, 16, 1, 12, 17, 0, 3, 0, 11, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 16, 0, 1, 17, 0, 3, 0, 12, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 16, 0, 1, 0, 9, 3, 0, 13, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 4, 5, 6, 7, 8, 18, 16, 0, 1, 0, 3, 15, 17, 14, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 16, 0, 1, 0, 0, 3, 17, 15, 9, 10, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 16, 0, 1, 0, 0, 3, 0, 17, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 19, 16, 0, 1, 0, 0, 3, 0, 18, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 16, 0, 1, 0, 0, 3, 0, 19, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 16, 0, 0, 10, 1, 2, 0, 9, 3, 0, 20, 9, 0, 0, 0]) (by decide +kernel)

theorem nd67 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 16), (6, 17), (7, 9), (4, 17), (5, 9), (3, 9), (13, 9), (15, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 12 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 0, 0, 19, 16, 0, 12, 0, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 4, 5, 6, 7, 9, 19, 20, 1, 12, 3, 2, 0, 17, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 5, 6, 7, 9, 19, 20, 1, 12, 4, 2, 0, 17, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 4, 17, 6, 7, 9, 19, 20, 1, 12, 5, 3, 0, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 4, 17, 0, 7, 9, 19, 20, 1, 12, 6, 3, 0, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 0, 6, 17, 9, 19, 20, 1, 12, 7, 3, 0, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 0, 17, 18, 16, 0, 12, 8, 0, 0, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 0, 7, 0, 8, 19, 20, 1, 12, 9, 3, 0, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 0, 0, 19, 16, 0, 12, 10, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 0, 0, 19, 16, 0, 12, 11, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 15, 4, 5, 6, 7, 9, 19, 20, 1, 12, 13, 3, 0, 17, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 4, 5, 6, 7, 9, 19, 20, 1, 12, 14, 2, 3, 17, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 17, 6, 7, 9, 19, 20, 1, 12, 15, 2, 4, 3, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 0, 6, 17, 9, 19, 20, 1, 12, 16, 3, 0, 0, 7, 8, 0, 10, 0]) (by decide +kernel)
  · exact nd66 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 0, 0, 19, 16, 0, 12, 18, 0, 0, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 0, 0, 18, 16, 0, 12, 19, 0, 0, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 0, 0, 19, 16, 0, 12, 20, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd68 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 16), (6, 17), (7, 9), (4, 17), (5, 9), (3, 9), (13, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 15 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 15, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 15, 1, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 15, 2, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 17, 6, 7, 9, 19, 20, 1, 2, 0, 3, 15, 5, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 17, 0, 7, 9, 19, 20, 1, 2, 0, 3, 15, 6, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 0, 6, 17, 9, 19, 20, 1, 2, 0, 3, 15, 7, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 17, 18, 16, 0, 1, 0, 0, 15, 8, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 0, 7, 0, 8, 19, 20, 1, 2, 0, 3, 15, 9, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 15, 10, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 15, 11, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 1, 0, 15, 12, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 2, 15, 13, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 15, 14, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 0, 6, 17, 9, 19, 20, 1, 2, 0, 3, 15, 16, 7, 8, 0, 10, 0]) (by decide +kernel)
  · exact nd67 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 15, 18, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 18, 16, 0, 1, 0, 0, 15, 19, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 15, 20, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd69 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 16), (6, 17), (7, 9), (4, 17), (5, 9), (3, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 13 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 1, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 17, 6, 7, 9, 19, 20, 1, 2, 0, 4, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 9, 0, 7, 0, 8, 19, 20, 1, 2, 0, 5, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 7, 17, 9, 19, 20, 1, 2, 0, 6, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 9, 0, 8, 19, 20, 1, 2, 0, 7, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 17, 18, 16, 0, 1, 0, 8, 0, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd68 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 10, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 11, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 19, 16, 0, 1, 1, 12, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 5, 17, 6, 7, 9, 19, 20, 1, 2, 0, 14, 4, 3, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 17, 6, 7, 9, 19, 20, 1, 2, 0, 15, 3, 4, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 9, 19, 20, 1, 2, 0, 16, 3, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 5, 6, 7, 9, 19, 20, 1, 2, 0, 17, 3, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 18, 0, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 18, 16, 0, 1, 0, 19, 0, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 20, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd70 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 16), (6, 17), (7, 9), (4, 17), (5, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 3 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 1, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 2, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 6, 5, 7, 17, 9, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 7, 5, 9, 0, 8, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 8, 0, 0, 0, 17, 18, 16, 0, 1, 0, 0, 3, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd69 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 10, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 11, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 12, 0, 0, 0, 0, 19, 16, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 13, 0, 0, 0, 0, 19, 16, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 14, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 15, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 16, 5, 6, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 17, 5, 6, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 18, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 19, 0, 0, 0, 0, 18, 16, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 20, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd71 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 16), (6, 17), (7, 9), (4, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 5 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 1, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 2, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 3, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 4, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 8, 0, 17, 18, 16, 0, 1, 0, 0, 3, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd70 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 10, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 11, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 12, 0, 0, 19, 16, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 13, 0, 0, 19, 16, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 14, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 15, 0, 0, 19, 16, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 16, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 17, 7, 9, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 18, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 19, 0, 0, 18, 16, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 20, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd72 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 16), (6, 17), (7, 9)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 4 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 1, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 2, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 3, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 7, 6, 17, 9, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 8, 0, 0, 17, 18, 16, 0, 1, 0, 0, 3, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 9, 7, 0, 8, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 10, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 11, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 12, 0, 0, 0, 19, 16, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 13, 0, 0, 0, 19, 16, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 14, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 15, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 16, 6, 17, 9, 19, 20, 1, 2, 0, 3, 4, 0, 7, 8, 0, 10, 0]) (by decide +kernel)
  · exact nd71 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 18, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 19, 0, 0, 0, 18, 16, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 20, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd73 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 16), (6, 17), (7, 16), (4, 17), (5, 16), (15, 17), (12, 17), (16, 10)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 19 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 16, 7, 8, 18, 16, 1, 2, 0, 3, 4, 0, 10, 9, 19, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 8, 19, 0, 0, 2, 0, 3, 4, 0, 10, 8, 0, 1, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 16, 7, 8, 18, 16, 1, 2, 0, 3, 4, 0, 10, 9, 19, 2, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 19, 0, 0, 1, 0, 0, 4, 0, 10, 8, 0, 3, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 16, 7, 8, 18, 16, 1, 2, 0, 3, 4, 0, 10, 9, 19, 4, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 6, 7, 16, 8, 19, 0, 0, 1, 0, 0, 3, 0, 10, 8, 0, 5, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 16, 7, 8, 18, 16, 1, 2, 0, 3, 4, 0, 10, 9, 19, 6, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 16, 7, 8, 18, 16, 1, 2, 0, 3, 4, 0, 10, 9, 19, 7, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 16, 7, 8, 18, 16, 1, 2, 0, 3, 4, 0, 10, 9, 19, 8, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 16, 7, 8, 18, 16, 1, 2, 0, 3, 4, 0, 10, 9, 19, 11, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 16, 7, 8, 18, 16, 1, 2, 2, 3, 4, 0, 10, 9, 19, 12, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 8, 19, 0, 0, 1, 0, 3, 4, 0, 10, 8, 0, 13, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 16, 7, 8, 18, 16, 1, 2, 0, 3, 4, 0, 10, 9, 19, 14, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 16, 7, 8, 18, 16, 1, 2, 0, 3, 4, 4, 10, 9, 19, 15, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 10, 1, 2, 0, 3, 4, 0, 8, 9, 19, 16, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 16, 19, 0, 0, 1, 0, 0, 3, 0, 7, 8, 0, 17, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 16, 7, 8, 18, 16, 1, 2, 0, 3, 4, 0, 10, 9, 19, 18, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 16, 7, 8, 18, 16, 1, 2, 0, 3, 4, 0, 10, 9, 19, 20, 0]) (by decide +kernel)

theorem nd74 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 16), (6, 17), (7, 16), (4, 17), (5, 16), (15, 17), (12, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 16 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [12, 2, 14, 4, 5, 6, 7, 8, 18, 16, 1, 0, 17, 0, 3, 0, 0, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 16, 7, 8, 18, 16, 0, 2, 0, 3, 4, 0, 1, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 4, 5, 6, 7, 8, 18, 16, 0, 1, 0, 3, 0, 17, 2, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 16, 7, 8, 18, 16, 0, 1, 0, 0, 4, 0, 3, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 17, 6, 7, 8, 18, 16, 0, 1, 0, 0, 3, 0, 4, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 6, 16, 7, 8, 18, 16, 0, 1, 0, 0, 3, 0, 5, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 7, 16, 8, 18, 16, 0, 1, 0, 0, 3, 0, 6, 9, 10, 0, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 16, 0, 1, 0, 0, 3, 0, 9, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd73 hM hE2
  · exact leaf_sound hM hE2 (F := [0, 2, 14, 4, 5, 6, 7, 8, 18, 16, 1, 12, 17, 0, 3, 0, 11, 9, 10, 0, 10]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 16, 0, 1, 17, 0, 3, 0, 12, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 16, 7, 8, 18, 16, 0, 1, 0, 3, 4, 0, 13, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 4, 5, 6, 7, 8, 18, 16, 0, 1, 0, 3, 15, 17, 14, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 16, 0, 1, 0, 0, 3, 17, 15, 9, 10, 0, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 16, 0, 1, 0, 0, 3, 0, 17, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 19, 16, 0, 1, 0, 0, 3, 0, 18, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 16, 0, 1, 0, 0, 3, 0, 19, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 0, 10, 1, 2, 0, 3, 4, 0, 20, 9, 0, 0, 0]) (by decide +kernel)

theorem nd75 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 16), (6, 17), (7, 16), (4, 17), (5, 16), (15, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 12 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 0, 0, 19, 16, 0, 12, 0, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 4, 5, 6, 7, 16, 0, 10, 1, 12, 3, 2, 0, 17, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 0, 5, 6, 7, 16, 0, 10, 1, 12, 4, 2, 0, 17, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 4, 17, 6, 7, 16, 0, 10, 1, 12, 5, 3, 0, 0, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 4, 17, 0, 7, 16, 0, 10, 1, 12, 6, 3, 0, 0, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 0, 6, 17, 16, 0, 10, 1, 12, 7, 3, 0, 0, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 0, 17, 18, 16, 0, 12, 8, 0, 0, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 0, 16, 0, 0, 19, 20, 1, 12, 9, 3, 0, 0, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 0, 0, 19, 16, 0, 12, 10, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 0, 0, 19, 16, 0, 12, 11, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 2, 15, 4, 5, 6, 7, 16, 0, 10, 1, 12, 13, 3, 0, 17, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 15, 4, 5, 6, 7, 16, 0, 10, 1, 12, 14, 2, 3, 17, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 17, 6, 7, 16, 0, 10, 1, 12, 15, 2, 4, 3, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 0, 5, 0, 6, 17, 16, 0, 10, 1, 12, 16, 3, 0, 0, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact nd74 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 0, 0, 19, 16, 0, 12, 18, 0, 0, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 0, 0, 18, 16, 0, 12, 19, 0, 0, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 0, 0, 0, 0, 0, 0, 0, 19, 16, 0, 12, 20, 0, 0, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd76 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 16), (6, 17), (7, 16), (4, 17), (5, 16)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 15 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 15, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 15, 1, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 15, 2, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 17, 6, 7, 16, 0, 10, 1, 2, 0, 3, 15, 5, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 4, 17, 0, 7, 16, 0, 10, 1, 2, 0, 3, 15, 6, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 0, 6, 17, 16, 0, 10, 1, 2, 0, 3, 15, 7, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 17, 18, 16, 0, 1, 0, 0, 15, 8, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 0, 16, 0, 0, 19, 20, 1, 2, 0, 3, 15, 9, 8, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 15, 10, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 15, 11, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 1, 0, 15, 12, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 2, 15, 13, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 15, 14, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 0, 6, 17, 16, 0, 10, 1, 2, 0, 3, 15, 16, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact nd75 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 15, 18, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 18, 16, 0, 1, 0, 0, 15, 19, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 0, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 15, 20, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd77 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 16), (6, 17), (7, 16), (4, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 5 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 1, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 2, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 3, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 4, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 8, 0, 17, 18, 16, 0, 1, 0, 0, 3, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 9, 7, 16, 0, 10, 1, 2, 0, 3, 4, 0, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 10, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 11, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 12, 0, 0, 19, 16, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 13, 0, 0, 19, 16, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 14, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 15, 0, 0, 19, 16, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact nd76 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 17, 7, 16, 0, 10, 1, 2, 0, 3, 4, 0, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 18, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 19, 0, 0, 18, 16, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 20, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd78 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 16), (6, 17), (7, 16)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 4 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 0, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 1, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 2, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 3, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 7, 6, 17, 16, 0, 10, 1, 2, 0, 3, 4, 0, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 8, 0, 0, 17, 18, 16, 0, 1, 0, 0, 3, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 9, 7, 0, 8, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 10, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 11, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 12, 0, 0, 0, 19, 16, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 13, 0, 0, 0, 19, 16, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 14, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 15, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 16, 6, 17, 16, 0, 10, 1, 2, 0, 3, 4, 0, 7, 9, 0, 0, 0]) (by decide +kernel)
  · exact nd77 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 18, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 19, 0, 0, 0, 18, 16, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 20, 0, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd79 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 16), (6, 17)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 7 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 1, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 2, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 3, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 4, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 5, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 6, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact nd72 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 10, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 11, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 12, 19, 16, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 13, 19, 16, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 14, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 15, 19, 16, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact nd78 hM hE2
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 18, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 19, 18, 16, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 20, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd80 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([(9, 16)] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 6 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 0, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 1, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 2, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 3, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 4, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 5, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 8, 17, 18, 16, 0, 1, 0, 0, 3, 0, 7, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 9, 8, 19, 20, 1, 2, 0, 3, 4, 0, 0, 8, 0, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 10, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 11, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 12, 0, 19, 16, 0, 1, 1, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 13, 0, 19, 16, 0, 1, 0, 2, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 14, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 15, 0, 19, 16, 0, 1, 0, 0, 3, 3, 8, 9, 0, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN
  · exact nd79 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 18, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 10, 9, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 19, 0, 18, 16, 0, 1, 0, 0, 3, 0, 8, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 20, 0, 19, 16, 0, 1, 0, 0, 3, 0, 8, 9, 0, 9, 0]) (by decide +kernel)

theorem nd81 {M : List (List ℕ)} (hM : Hyp M)
    (hE : ∀ e ∈ ([] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 []) : Goal M := by
  refine step hM 9 (by decide) (by decide) _ hE ?_
  intro w hw hwx hwN hE2
  interval_cases w
  · exact nd17 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 1, 0, 2, 0, 3, 4, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd31 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 17, 18, 3, 0, 1, 0, 0, 4, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd41 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 6, 7, 16, 17, 18, 5, 0, 1, 0, 0, 3, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd53 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 16, 17, 18, 7, 0, 1, 0, 0, 3, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd64 hM hE2
  · exact absurd rfl hwx
  · exact absurd (by decide) hwN
  · exact leaf_sound hM hE2 (F := [12, 13, 14, 5, 6, 7, 16, 17, 18, 11, 0, 1, 2, 3, 4, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 13, 14, 5, 6, 7, 16, 17, 18, 12, 0, 2, 1, 3, 4, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 17, 18, 13, 0, 1, 0, 3, 4, 0, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 15, 5, 6, 7, 16, 17, 18, 14, 0, 1, 0, 0, 3, 4, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 5, 6, 7, 16, 17, 18, 15, 0, 1, 0, 0, 4, 3, 8, 9, 10, 0, 0]) (by decide +kernel)
  · exact nd80 hM hE2
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 17, 0, 1, 0, 0, 3, 0, 0, 9, 10, 0, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 19, 18, 0, 1, 0, 0, 3, 0, 0, 9, 9, 10, 0]) (by decide +kernel)
  · exact leaf_sound hM hE2 (F := [11, 2, 14, 4, 5, 6, 7, 8, 18, 19, 0, 1, 0, 0, 3, 0, 0, 9, 10, 9, 0]) (by decide +kernel)
  · exact absurd (by decide) hwN

theorem root_ok {M : List (List ℕ)} (hM : Hyp M) : Goal M := nd81 hM (by simp)

end PEqualNP.Outside.L_lib_29424_aux

open PEqualNP.Outside.L_lib_29424_aux in
theorem PEqualNP.Outside.L_lib_29424 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 6], [6, 7], [7, 16], [8, 17], [18, 19], [10, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [7, 8], [8, 9], [9, 10, 19], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ hM
  exact root_ok (M := M) hM
