import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28977_aux

theorem ext3 (L : List ℕ) (a b v : ℕ) (hL : ∀ w ∈ L, w < 10 ∧ w ≠ v) (hc : 3 ≤ L.toFinset.card) :
    ∃ w, w ∈ L ∧ w < 10 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b := by
  by_contra h
  push_neg at h
  have hs : L.toFinset ⊆ {a, b} := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨h1, h2⟩ := hL x hx
    by_cases ha : x = a
    · simp [ha]
    · have := h x hx h1 h2 ha
      simp [this]
  have h1 := Finset.card_le_card hs
  have h2 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

theorem key (M : List (List ℕ)) (A B : List ℕ) (h3 : 3 ∈ A) (h5 : 5 ∈ B)
    (hd : ∀ a ∈ A, a ∉ B)
    (hA : ∀ a ∈ A, ∃ b ∈ A, b ∈ M.getD a [])
    (hB : ∀ a ∈ B, ∃ b ∈ B, b ∈ M.getD a []) :
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  let s : ℕ → ℕ := fun a => if h : a ∈ A then Classical.choose (hA a h) else a
  let t : ℕ → ℕ := fun a => if h : a ∈ B then Classical.choose (hB a h) else a
  have hs : ∀ a ∈ A, s a ∈ A ∧ s a ∈ M.getD a [] := by
    intro a h
    simp only [s, dif_pos h]
    exact Classical.choose_spec (hA a h)
  have ht : ∀ a ∈ B, t a ∈ B ∧ t a ∈ M.getD a [] := by
    intro a h
    simp only [t, dif_pos h]
    exact Classical.choose_spec (hB a h)
  have pA : ∀ i, s^[i] 3 ∈ A := by
    intro i
    induction i with
    | zero => exact h3
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hs _ ih).1
  have qB : ∀ i, t^[i] 5 ∈ B := by
    intro i
    induction i with
    | zero => exact h5
    | succ n ih => rw [Function.iterate_succ_apply']; exact (ht _ ih).1
  refine ⟨fun i => s^[i] 3, fun i => t^[i] 5, rfl, rfl, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · show s^[i+1] 3 ∈ _
      rw [Function.iterate_succ_apply']
      exact (hs _ (pA i)).2
    · show t^[i+1] 5 ∈ _
      rw [Function.iterate_succ_apply']
      exact (ht _ (qB i)).2
  · intro i j h
    have h' : s^[i] 3 = t^[j] 5 := h
    exact hd _ (pA i) (h' ▸ qB j)

end PEqualNP.Outside.L_lib_28977_aux

open PEqualNP.Outside.L_lib_28977_aux in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_28977 : let N : List (List ℕ) := [[5, 6], [2, 3], [7, 8], [0, 4], [0, 9], [1, 2, 6], [1, 2], [3, 4, 8], [3, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ hM
  have h0_5 : 5 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 5 (by simp [N])
  have h0_6 : 6 ∈ M.getD 0 [] := (hM 0 (by norm_num)).1 6 (by simp [N])
  have h1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 2 (by simp [N])
  have h1_3 : 3 ∈ M.getD 1 [] := (hM 1 (by norm_num)).1 3 (by simp [N])
  have h2_7 : 7 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 7 (by simp [N])
  have h2_8 : 8 ∈ M.getD 2 [] := (hM 2 (by norm_num)).1 8 (by simp [N])
  have h3_0 : 0 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 0 (by simp [N])
  have h3_4 : 4 ∈ M.getD 3 [] := (hM 3 (by norm_num)).1 4 (by simp [N])
  have h4_0 : 0 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 0 (by simp [N])
  have h4_9 : 9 ∈ M.getD 4 [] := (hM 4 (by norm_num)).1 9 (by simp [N])
  have h5_1 : 1 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 1 (by simp [N])
  have h5_2 : 2 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 2 (by simp [N])
  have h5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by norm_num)).1 6 (by simp [N])
  have h6_1 : 1 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 1 (by simp [N])
  have h6_2 : 2 ∈ M.getD 6 [] := (hM 6 (by norm_num)).1 2 (by simp [N])
  have h7_3 : 3 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 3 (by simp [N])
  have h7_4 : 4 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 4 (by simp [N])
  have h7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by norm_num)).1 8 (by simp [N])
  have h8_3 : 3 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 3 (by simp [N])
  have h8_4 : 4 ∈ M.getD 8 [] := (hM 8 (by norm_num)).1 4 (by simp [N])
  have h9_0 : 0 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 0 (by simp [N])
  have h9_1 : 1 ∈ M.getD 9 [] := (hM 9 (by norm_num)).1 1 (by simp [N])
  obtain ⟨w0, hw0, l0, n0, a0, b0⟩ := ext3 _ 5 6 0 (hM 0 (by norm_num)).2.1 (hM 0 (by norm_num)).2.2
  obtain ⟨w1, hw1, l1, n1, a1, b1⟩ := ext3 _ 2 3 1 (hM 1 (by norm_num)).2.1 (hM 1 (by norm_num)).2.2
  obtain ⟨w2, hw2, l2, n2, a2, b2⟩ := ext3 _ 7 8 2 (hM 2 (by norm_num)).2.1 (hM 2 (by norm_num)).2.2
  obtain ⟨w3, hw3, l3, n3, a3, b3⟩ := ext3 _ 0 4 3 (hM 3 (by norm_num)).2.1 (hM 3 (by norm_num)).2.2
  obtain ⟨w4, hw4, l4, n4, a4, b4⟩ := ext3 _ 0 9 4 (hM 4 (by norm_num)).2.1 (hM 4 (by norm_num)).2.2
  obtain ⟨w6, hw6, l6, n6, a6, b6⟩ := ext3 _ 1 2 6 (hM 6 (by norm_num)).2.1 (hM 6 (by norm_num)).2.2
  obtain ⟨w8, hw8, l8, n8, a8, b8⟩ := ext3 _ 3 4 8 (hM 8 (by norm_num)).2.1 (hM 8 (by norm_num)).2.2
  obtain ⟨w9, hw9, l9, n9, a9, b9⟩ := ext3 _ 0 1 9 (hM 9 (by norm_num)).2.1 (hM 9 (by norm_num)).2.2
  interval_cases w8 <;> (try omega)
  · -- w8 = 0
    exact key M [1, 3, 4, 9] [0, 2, 5, 6, 7, 8] (by decide) (by decide) (by decide)
      (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨3, by decide, h1_3⟩, ⟨4, by decide, h3_4⟩, ⟨9, by decide, h4_9⟩, ⟨1, by decide, h9_1⟩])
      (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl; exacts [⟨5, by decide, h0_5⟩, ⟨7, by decide, h2_7⟩, ⟨2, by decide, h5_2⟩, ⟨2, by decide, h6_2⟩, ⟨8, by decide, h7_8⟩, ⟨0, by decide, hw8⟩])
  · -- w8 = 1
    interval_cases w6 <;> (try omega)
    · -- w6 = 0
      exact key M [0, 3, 6] [1, 2, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide)
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl; exacts [⟨6, by decide, h0_6⟩, ⟨0, by decide, h3_0⟩, ⟨0, by decide, hw6⟩])
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl; exacts [⟨2, by decide, h1_2⟩, ⟨7, by decide, h2_7⟩, ⟨9, by decide, h4_9⟩, ⟨1, by decide, h5_1⟩, ⟨4, by decide, h7_4⟩, ⟨4, by decide, h8_4⟩, ⟨1, by decide, h9_1⟩])
    · -- w6 = 3
      exact key M [0, 3, 6] [1, 2, 4, 5, 7, 8, 9] (by decide) (by decide) (by decide)
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl; exacts [⟨6, by decide, h0_6⟩, ⟨0, by decide, h3_0⟩, ⟨3, by decide, hw6⟩])
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl; exacts [⟨2, by decide, h1_2⟩, ⟨7, by decide, h2_7⟩, ⟨9, by decide, h4_9⟩, ⟨1, by decide, h5_1⟩, ⟨4, by decide, h7_4⟩, ⟨4, by decide, h8_4⟩, ⟨1, by decide, h9_1⟩])
    · -- w6 = 4
      exact key M [0, 3, 4, 6] [1, 2, 5, 7, 8, 9] (by decide) (by decide) (by decide)
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨6, by decide, h0_6⟩, ⟨0, by decide, h3_0⟩, ⟨0, by decide, h4_0⟩, ⟨4, by decide, hw6⟩])
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl; exacts [⟨2, by decide, h1_2⟩, ⟨7, by decide, h2_7⟩, ⟨1, by decide, h5_1⟩, ⟨8, by decide, h7_8⟩, ⟨1, by decide, hw8⟩, ⟨1, by decide, h9_1⟩])
    · -- w6 = 5
      exact key M [1, 3, 4, 9] [0, 5, 6] (by decide) (by decide) (by decide)
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨3, by decide, h1_3⟩, ⟨4, by decide, h3_4⟩, ⟨9, by decide, h4_9⟩, ⟨1, by decide, h9_1⟩])
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl; exacts [⟨5, by decide, h0_5⟩, ⟨6, by decide, h5_6⟩, ⟨5, by decide, hw6⟩])
    · -- w6 = 7
      exact key M [0, 3, 6, 7] [1, 2, 4, 5, 8, 9] (by decide) (by decide) (by decide)
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨6, by decide, h0_6⟩, ⟨0, by decide, h3_0⟩, ⟨7, by decide, hw6⟩, ⟨3, by decide, h7_3⟩])
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl; exacts [⟨2, by decide, h1_2⟩, ⟨8, by decide, h2_8⟩, ⟨9, by decide, h4_9⟩, ⟨1, by decide, h5_1⟩, ⟨4, by decide, h8_4⟩, ⟨1, by decide, h9_1⟩])
    · -- w6 = 8
      exact key M [0, 3, 6, 8] [1, 2, 4, 5, 7, 9] (by decide) (by decide) (by decide)
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨6, by decide, h0_6⟩, ⟨0, by decide, h3_0⟩, ⟨8, by decide, hw6⟩, ⟨3, by decide, h8_3⟩])
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl; exacts [⟨2, by decide, h1_2⟩, ⟨7, by decide, h2_7⟩, ⟨9, by decide, h4_9⟩, ⟨1, by decide, h5_1⟩, ⟨4, by decide, h7_4⟩, ⟨1, by decide, h9_1⟩])
    · -- w6 = 9
      exact key M [0, 3, 6, 9] [1, 2, 5, 7, 8] (by decide) (by decide) (by decide)
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨6, by decide, h0_6⟩, ⟨0, by decide, h3_0⟩, ⟨9, by decide, hw6⟩, ⟨0, by decide, h9_0⟩])
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl; exacts [⟨2, by decide, h1_2⟩, ⟨7, by decide, h2_7⟩, ⟨1, by decide, h5_1⟩, ⟨8, by decide, h7_8⟩, ⟨1, by decide, hw8⟩])
  · -- w8 = 2
    exact key M [0, 1, 3, 6] [2, 5, 7, 8] (by decide) (by decide) (by decide)
      (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨6, by decide, h0_6⟩, ⟨3, by decide, h1_3⟩, ⟨0, by decide, h3_0⟩, ⟨1, by decide, h6_1⟩])
      (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨7, by decide, h2_7⟩, ⟨2, by decide, h5_2⟩, ⟨8, by decide, h7_8⟩, ⟨2, by decide, hw8⟩])
  · -- w8 = 5
    exact key M [0, 1, 3, 6] [2, 5, 7, 8] (by decide) (by decide) (by decide)
      (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨6, by decide, h0_6⟩, ⟨3, by decide, h1_3⟩, ⟨0, by decide, h3_0⟩, ⟨1, by decide, h6_1⟩])
      (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨7, by decide, h2_7⟩, ⟨2, by decide, h5_2⟩, ⟨8, by decide, h7_8⟩, ⟨5, by decide, hw8⟩])
  · -- w8 = 6
    exact key M [1, 3, 4, 9] [0, 2, 5, 6, 7, 8] (by decide) (by decide) (by decide)
      (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨3, by decide, h1_3⟩, ⟨4, by decide, h3_4⟩, ⟨9, by decide, h4_9⟩, ⟨1, by decide, h9_1⟩])
      (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl; exacts [⟨5, by decide, h0_5⟩, ⟨7, by decide, h2_7⟩, ⟨2, by decide, h5_2⟩, ⟨2, by decide, h6_2⟩, ⟨8, by decide, h7_8⟩, ⟨6, by decide, hw8⟩])
  · -- w8 = 7
    exact key M [0, 1, 3, 6] [2, 5, 7, 8] (by decide) (by decide) (by decide)
      (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨6, by decide, h0_6⟩, ⟨3, by decide, h1_3⟩, ⟨0, by decide, h3_0⟩, ⟨1, by decide, h6_1⟩])
      (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨7, by decide, h2_7⟩, ⟨2, by decide, h5_2⟩, ⟨8, by decide, h7_8⟩, ⟨7, by decide, hw8⟩])
  · -- w8 = 9
    interval_cases w4 <;> (try omega)
    · -- w4 = 1
      exact key M [1, 3, 4] [0, 2, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide)
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl; exacts [⟨3, by decide, h1_3⟩, ⟨4, by decide, h3_4⟩, ⟨1, by decide, hw4⟩])
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl; exacts [⟨5, by decide, h0_5⟩, ⟨7, by decide, h2_7⟩, ⟨2, by decide, h5_2⟩, ⟨2, by decide, h6_2⟩, ⟨8, by decide, h7_8⟩, ⟨9, by decide, hw8⟩, ⟨0, by decide, h9_0⟩])
    · -- w4 = 2
      exact key M [0, 1, 3, 6] [2, 4, 5, 7, 8] (by decide) (by decide) (by decide)
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨6, by decide, h0_6⟩, ⟨3, by decide, h1_3⟩, ⟨0, by decide, h3_0⟩, ⟨1, by decide, h6_1⟩])
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl; exacts [⟨7, by decide, h2_7⟩, ⟨2, by decide, hw4⟩, ⟨2, by decide, h5_2⟩, ⟨4, by decide, h7_4⟩, ⟨4, by decide, h8_4⟩])
    · -- w4 = 3
      exact key M [3, 4] [0, 1, 2, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide)
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl; exacts [⟨4, by decide, h3_4⟩, ⟨3, by decide, hw4⟩])
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl; exacts [⟨5, by decide, h0_5⟩, ⟨2, by decide, h1_2⟩, ⟨7, by decide, h2_7⟩, ⟨1, by decide, h5_1⟩, ⟨1, by decide, h6_1⟩, ⟨8, by decide, h7_8⟩, ⟨9, by decide, hw8⟩, ⟨0, by decide, h9_0⟩])
    · -- w4 = 5
      exact key M [0, 1, 3, 6] [2, 4, 5, 7, 8] (by decide) (by decide) (by decide)
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨6, by decide, h0_6⟩, ⟨3, by decide, h1_3⟩, ⟨0, by decide, h3_0⟩, ⟨1, by decide, h6_1⟩])
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl; exacts [⟨7, by decide, h2_7⟩, ⟨5, by decide, hw4⟩, ⟨2, by decide, h5_2⟩, ⟨4, by decide, h7_4⟩, ⟨4, by decide, h8_4⟩])
    · -- w4 = 6
      exact key M [1, 3, 4, 6] [0, 2, 5, 7, 8, 9] (by decide) (by decide) (by decide)
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨3, by decide, h1_3⟩, ⟨4, by decide, h3_4⟩, ⟨6, by decide, hw4⟩, ⟨1, by decide, h6_1⟩])
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl; exacts [⟨5, by decide, h0_5⟩, ⟨7, by decide, h2_7⟩, ⟨2, by decide, h5_2⟩, ⟨8, by decide, h7_8⟩, ⟨9, by decide, hw8⟩, ⟨0, by decide, h9_0⟩])
    · -- w4 = 7
      exact key M [3, 4, 7] [0, 1, 2, 5, 6, 8, 9] (by decide) (by decide) (by decide)
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl; exacts [⟨4, by decide, h3_4⟩, ⟨7, by decide, hw4⟩, ⟨3, by decide, h7_3⟩])
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl; exacts [⟨5, by decide, h0_5⟩, ⟨2, by decide, h1_2⟩, ⟨8, by decide, h2_8⟩, ⟨1, by decide, h5_1⟩, ⟨1, by decide, h6_1⟩, ⟨9, by decide, hw8⟩, ⟨0, by decide, h9_0⟩])
    · -- w4 = 8
      exact key M [0, 1, 3, 6] [2, 4, 5, 7, 8] (by decide) (by decide) (by decide)
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl; exacts [⟨6, by decide, h0_6⟩, ⟨3, by decide, h1_3⟩, ⟨0, by decide, h3_0⟩, ⟨1, by decide, h6_1⟩])
        (fun a ha => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl; exacts [⟨7, by decide, h2_7⟩, ⟨8, by decide, hw4⟩, ⟨2, by decide, h5_2⟩, ⟨4, by decide, h7_4⟩, ⟨4, by decide, h8_4⟩])
