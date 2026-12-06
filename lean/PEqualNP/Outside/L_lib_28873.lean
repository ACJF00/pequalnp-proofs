import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 20000000 in
theorem PEqualNP.Outside.L_lib_28873 : let N : List (List ℕ) := [[1, 2, 4], [0, 2, 3], [3, 4], [0, 2, 4], [1, 2, 3]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
     (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
     (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hne⟩
  obtain ⟨a0, b0⟩ := hstep 0
  obtain ⟨a1, b1⟩ := hstep 1
  have n0_0 := hne 0 0; have n0_1 := hne 0 1; have n0_2 := hne 0 2
  have n1_0 := hne 1 0; have n1_1 := hne 1 1; have n1_2 := hne 1 2
  have n2_0 := hne 2 0; have n2_1 := hne 2 1; have n2_2 := hne 2 2
  clear hne hstep
  generalize p 0 = x0 at *
  generalize p 1 = x1 at *
  generalize p 2 = x2 at *
  generalize q 0 = y0 at *
  generalize q 1 = y1 at *
  generalize q 2 = y2 at *
  subst hp0
  subst hq0
  simp [N] at a0
  rcases a0 with rfl | rfl | rfl
  · omega
  · simp [N] at b0
    rcases b0 with rfl | rfl | rfl
    · omega
    · omega
    · simp [N] at a1
      rcases a1 with rfl | rfl
      · omega
      · simp [N] at b1
        rcases b1 with rfl | rfl | rfl
        · omega
        · omega
        · omega
  · simp [N] at b0
    rcases b0 with rfl | rfl | rfl
    · omega
    · simp [N] at a1
      rcases a1 with rfl | rfl | rfl
      · omega
      · omega
      · simp [N] at b1
        rcases b1 with rfl | rfl
        · omega
        · omega
    · simp [N] at a1
      rcases a1 with rfl | rfl | rfl
      · omega
      · simp [N] at b1
        rcases b1 with rfl | rfl | rfl
        · omega
        · omega
        · omega
      · omega
