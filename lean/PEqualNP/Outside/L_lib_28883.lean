import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_28883_aux

theorem leaf (E : ℕ → ℕ → Prop) (A B : List ℕ) (f g : ℕ → ℕ)
    (h1 : 1 ∈ A) (h2 : 2 ∈ B) (hA : ∀ v ∈ A, f v ∈ A ∧ E v (f v))
    (hB : ∀ v ∈ B, g v ∈ B ∧ E v (g v)) (hd : ∀ v ∈ A, v ∉ B) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧ (∀ i : ℕ, (E (p i) (p (i + 1)) ∧ E (q i) (q (i + 1)))) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have pA : ∀ i, f^[i] 1 ∈ A := by
    intro i
    induction i with
    | zero => simpa using h1
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hA _ ih).1
  have qB : ∀ i, g^[i] 2 ∈ B := by
    intro i
    induction i with
    | zero => simpa using h2
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hB _ ih).1
  refine ⟨fun i => f^[i] 1, fun i => g^[i] 2, rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    exact ⟨(hA _ (pA i)).2, (hB _ (qB i)).2⟩
  · intro i j hij
    have hq := qB j
    have he : f^[i] 1 = g^[j] 2 := hij
    rw [← he] at hq
    exact hd _ (pA i) hq

theorem extra (l : List ℕ) (a b : ℕ) (h : 3 ≤ l.toFinset.card) : ∃ w ∈ l, w ≠ a ∧ w ≠ b := by
  by_contra hc
  push_neg at hc
  have hs : l.toFinset ⊆ {a, b} := by
    intro x hx
    rw [List.mem_toFinset] at hx
    by_cases hxa : x = a
    · simp [hxa]
    · simp [hc x hx hxa]
  have h1 := Finset.card_le_card hs
  have h2 : ({a, b} : Finset ℕ).card ≤ 2 := by
    calc ({a, b} : Finset ℕ).card ≤ ({b} : Finset ℕ).card + 1 := Finset.card_insert_le a {b}
      _ = 2 := by simp
  omega

end PEqualNP.Outside.L_lib_28883_aux

open PEqualNP.Outside.L_lib_28883_aux in
theorem PEqualNP.Outside.L_lib_28883 : let N : List (List ℕ) := [[3, 6], [0, 6], [4, 5], [4, 7], [5, 8], [1, 9], [2, 7], [2, 8], [2, 9], [1, 2]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  have e0_3 : 3 ∈ M.getD 0 [] := (h 0 (by norm_num)).1 3 (by simp [N])
  have e0_6 : 6 ∈ M.getD 0 [] := (h 0 (by norm_num)).1 6 (by simp [N])
  have e1_0 : 0 ∈ M.getD 1 [] := (h 1 (by norm_num)).1 0 (by simp [N])
  have e1_6 : 6 ∈ M.getD 1 [] := (h 1 (by norm_num)).1 6 (by simp [N])
  have e2_4 : 4 ∈ M.getD 2 [] := (h 2 (by norm_num)).1 4 (by simp [N])
  have e2_5 : 5 ∈ M.getD 2 [] := (h 2 (by norm_num)).1 5 (by simp [N])
  have e3_4 : 4 ∈ M.getD 3 [] := (h 3 (by norm_num)).1 4 (by simp [N])
  have e3_7 : 7 ∈ M.getD 3 [] := (h 3 (by norm_num)).1 7 (by simp [N])
  have e4_5 : 5 ∈ M.getD 4 [] := (h 4 (by norm_num)).1 5 (by simp [N])
  have e4_8 : 8 ∈ M.getD 4 [] := (h 4 (by norm_num)).1 8 (by simp [N])
  have e5_1 : 1 ∈ M.getD 5 [] := (h 5 (by norm_num)).1 1 (by simp [N])
  have e5_9 : 9 ∈ M.getD 5 [] := (h 5 (by norm_num)).1 9 (by simp [N])
  have e6_2 : 2 ∈ M.getD 6 [] := (h 6 (by norm_num)).1 2 (by simp [N])
  have e6_7 : 7 ∈ M.getD 6 [] := (h 6 (by norm_num)).1 7 (by simp [N])
  have e7_2 : 2 ∈ M.getD 7 [] := (h 7 (by norm_num)).1 2 (by simp [N])
  have e7_8 : 8 ∈ M.getD 7 [] := (h 7 (by norm_num)).1 8 (by simp [N])
  have e8_2 : 2 ∈ M.getD 8 [] := (h 8 (by norm_num)).1 2 (by simp [N])
  have e8_9 : 9 ∈ M.getD 8 [] := (h 8 (by norm_num)).1 9 (by simp [N])
  have e9_1 : 1 ∈ M.getD 9 [] := (h 9 (by norm_num)).1 1 (by simp [N])
  have e9_2 : 2 ∈ M.getD 9 [] := (h 9 (by norm_num)).1 2 (by simp [N])
  obtain ⟨x, hx, hxa, hxb⟩ := extra _ 5 8 (h 4 (by norm_num)).2.2
  obtain ⟨hlt, hne⟩ := (h 4 (by norm_num)).2.1 x hx
  interval_cases x
  · clear hxa hxb hne hlt
    exact leaf (fun v w => w ∈ M.getD v []) [0, 1, 3, 4] [2, 5, 6, 7, 8, 9] (fun v => [3, 0, 0, 4, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 5, 0, 0, 9, 2, 2, 2, 2].getD v 0) (by decide) (by decide)
      (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
      (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
      (by decide)
  · clear hxa hxb hne hlt
    exact leaf (fun v w => w ∈ M.getD v []) [0, 1, 3, 4] [2, 5, 6, 7, 8, 9] (fun v => [3, 0, 0, 4, 1, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 5, 0, 0, 9, 2, 2, 2, 2].getD v 0) (by decide) (by decide)
      (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
      (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
      (by decide)
  · clear hxa hxb hne hlt
    exact leaf (fun v w => w ∈ M.getD v []) [1, 6, 7, 8, 9] [0, 2, 3, 4] (fun v => [0, 6, 0, 0, 0, 0, 7, 8, 9, 1].getD v 0) (fun v => [3, 0, 4, 4, 2, 0, 0, 0, 0, 0].getD v 0) (by decide) (by decide)
      (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
      (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
      (by decide)
  · clear hxa hxb hne hlt
    exact leaf (fun v w => w ∈ M.getD v []) [0, 1, 3, 4] [2, 5, 6, 7, 8, 9] (fun v => [3, 0, 0, 4, 3, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 5, 0, 0, 9, 2, 2, 2, 2].getD v 0) (by decide) (by decide)
      (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
      (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
      (by decide)
  · exact absurd rfl hne
  · exact absurd rfl hxa
  · clear hxa hxb hne hlt
    exact leaf (fun v w => w ∈ M.getD v []) [0, 1, 3, 7, 8, 9] [2, 4, 6] (fun v => [3, 0, 0, 7, 0, 0, 0, 8, 9, 1].getD v 0) (fun v => [0, 0, 4, 0, 6, 0, 2, 0, 0, 0].getD v 0) (by decide) (by decide)
      (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
      (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
      (by decide)
  · clear hxa hxb hne hlt
    obtain ⟨x, hx, hxa, hxb⟩ := extra _ 2 8 (h 7 (by norm_num)).2.2
    obtain ⟨hlt, hne⟩ := (h 7 (by norm_num)).2.1 x hx
    interval_cases x
    · clear hxa hxb hne hlt
      exact leaf (fun v w => w ∈ M.getD v []) [0, 1, 3, 7] [2, 4, 5, 6, 8, 9] (fun v => [3, 0, 0, 7, 0, 0, 0, 0, 0, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 9, 2, 0, 2, 2].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    · clear hxa hxb hne hlt
      exact leaf (fun v w => w ∈ M.getD v []) [1, 6, 7] [0, 2, 3, 4, 5, 8, 9] (fun v => [0, 6, 0, 0, 0, 0, 7, 1, 0, 0].getD v 0) (fun v => [3, 0, 4, 4, 5, 9, 0, 0, 2, 2].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    · exact absurd rfl hxa
    · clear hxa hxb hne hlt
      exact leaf (fun v w => w ∈ M.getD v []) [0, 1, 3, 7] [2, 4, 5, 6, 8, 9] (fun v => [3, 0, 0, 7, 0, 0, 0, 3, 0, 0].getD v 0) (fun v => [0, 0, 4, 0, 5, 9, 2, 0, 2, 2].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    · clear hxa hxb hne hlt
      exact leaf (fun v w => w ∈ M.getD v []) [1, 4, 6, 7] [2, 5, 8, 9] (fun v => [0, 6, 0, 0, 7, 0, 7, 4, 0, 0].getD v 0) (fun v => [0, 0, 5, 0, 0, 9, 0, 0, 2, 2].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    · clear hxa hxb hne hlt
      exact leaf (fun v w => w ∈ M.getD v []) [1, 5, 6, 7] [0, 2, 3, 4, 8, 9] (fun v => [0, 6, 0, 0, 0, 1, 7, 5, 0, 0].getD v 0) (fun v => [3, 0, 4, 4, 8, 0, 0, 0, 2, 2].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    · clear hxa hxb hne hlt
      exact leaf (fun v w => w ∈ M.getD v []) [1, 6, 7] [0, 2, 3, 4, 5, 8, 9] (fun v => [0, 6, 0, 0, 0, 0, 7, 6, 0, 0].getD v 0) (fun v => [3, 0, 4, 4, 5, 9, 0, 0, 2, 2].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    · exact absurd rfl hne
    · exact absurd rfl hxb
    · clear hxa hxb hne hlt
      exact leaf (fun v w => w ∈ M.getD v []) [1, 6, 7, 9] [0, 2, 3, 4, 8] (fun v => [0, 6, 0, 0, 0, 0, 7, 9, 0, 1].getD v 0) (fun v => [3, 0, 4, 4, 8, 0, 0, 0, 2, 0].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
  · exact absurd rfl hxb
  · clear hxa hxb hne hlt
    obtain ⟨x, hx, hxa, hxb⟩ := extra _ 1 9 (h 5 (by norm_num)).2.2
    obtain ⟨hlt, hne⟩ := (h 5 (by norm_num)).2.1 x hx
    interval_cases x
    · clear hxa hxb hne hlt
      exact leaf (fun v w => w ∈ M.getD v []) [1, 6, 7, 8, 9] [0, 2, 3, 4, 5] (fun v => [0, 6, 0, 0, 0, 0, 7, 8, 9, 1].getD v 0) (fun v => [3, 0, 4, 4, 5, 0, 0, 0, 0, 0].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    · exact absurd rfl hxa
    · clear hxa hxb hne hlt
      exact leaf (fun v w => w ∈ M.getD v []) [0, 1, 3, 4, 9] [2, 5, 6, 7, 8] (fun v => [3, 0, 0, 4, 9, 0, 0, 0, 0, 1].getD v 0) (fun v => [0, 0, 5, 0, 0, 2, 2, 2, 2, 0].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    · clear hxa hxb hne hlt
      exact leaf (fun v w => w ∈ M.getD v []) [1, 6, 7, 8, 9] [0, 2, 3, 4, 5] (fun v => [0, 6, 0, 0, 0, 0, 7, 8, 9, 1].getD v 0) (fun v => [3, 0, 4, 4, 5, 3, 0, 0, 0, 0].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    · clear hxa hxb hne hlt
      exact leaf (fun v w => w ∈ M.getD v []) [1, 6, 7, 8, 9] [0, 2, 3, 4, 5] (fun v => [0, 6, 0, 0, 0, 0, 7, 8, 9, 1].getD v 0) (fun v => [3, 0, 4, 4, 5, 4, 0, 0, 0, 0].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    · exact absurd rfl hne
    · clear hxa hxb hne hlt
      exact leaf (fun v w => w ∈ M.getD v []) [0, 1, 3, 4, 9] [2, 5, 6, 7, 8] (fun v => [3, 0, 0, 4, 9, 0, 0, 0, 0, 1].getD v 0) (fun v => [0, 0, 5, 0, 0, 6, 2, 2, 2, 0].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    · clear hxa hxb hne hlt
      exact leaf (fun v w => w ∈ M.getD v []) [0, 1, 3, 4, 9] [2, 5, 6, 7, 8] (fun v => [3, 0, 0, 4, 9, 0, 0, 0, 0, 1].getD v 0) (fun v => [0, 0, 5, 0, 0, 7, 2, 2, 2, 0].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    · clear hxa hxb hne hlt
      exact leaf (fun v w => w ∈ M.getD v []) [0, 1, 3, 4, 9] [2, 5, 6, 7, 8] (fun v => [3, 0, 0, 4, 9, 0, 0, 0, 0, 1].getD v 0) (fun v => [0, 0, 5, 0, 0, 8, 2, 2, 2, 0].getD v 0) (by decide) (by decide)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by assumption⟩)
        (by decide)
    · exact absurd rfl hxb
