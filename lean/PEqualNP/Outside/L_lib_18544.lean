import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18544 : let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (volt : Fin n → Fin n → ZMod 3) (c : Fin n → ZMod 3),
  (∀ u v : Fin n, adj u v = true → c v + volt u v ≠ c u) →
  let deg : Fin n → ℕ := fun u => (Finset.univ.filter (fun w : Fin n => adj u w = true)).card;
  let dP : Fin n → ℕ := fun u => (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ c w + volt u w = c u + 1)).card;
  let dM : Fin n → ℕ := fun u => (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ c w + volt u w = c u + 2)).card;
  let S1 : Fin n → ℤ := fun u => (Finset.univ.filter (fun w : Fin n => adj u w = true)).sum (fun w => u1 (c w + volt u w));
  let S2 : Fin n → ℤ := fun u => (Finset.univ.filter (fun w : Fin n => adj u w = true)).sum (fun w => u2 (c w + volt u w));
  let reDot : Fin n → ℤ := fun u => u1 (c u) * S1 u + 3 * u2 (c u) * S2 u;
  let imDot : Fin n → ℤ := fun u => u1 (c u) * S2 u - u2 (c u) * S1 u;
  (∀ u : Fin n,
    deg u = dP u + dM u ∧
    reDot u + 2 * (deg u : ℤ) = 0 ∧
    imDot u = 2 * ((dP u : ℤ) - (dM u : ℤ)) ∧
    reDot u * reDot u + 3 * imDot u * imDot u =
      4 * (deg u : ℤ) * (deg u : ℤ) + 12 * ((dP u : ℤ) - (dM u : ℤ)) * ((dP u : ℤ) - (dM u : ℤ)) ∧
    (deg u % 2 = 1 → imDot u ≠ 0 ∧ 4 ≤ imDot u * imDot u ∧ 12 ≤ 3 * imDot u * imDot u)) ∧
  ((∀ u : Fin n, deg u % 2 = 1) →
    12 * (n : ℤ) ≤ (Finset.univ : Finset (Fin n)).sum (fun u => 3 * imDot u * imDot u)) := by
  intro u1 u2 n adj volt c hc deg dP dM S1 S2 reDot imDot
  have hre : ∀ a x : ZMod 3, x ≠ a → u1 a * u1 x + 3 * u2 a * u2 x = -2 := by
    simp only [u1, u2]; decide
  have him : ∀ a x : ZMod 3, x ≠ a → u1 a * u2 x - u2 a * u1 x =
      2 * ((if x = a + 1 then (1:ℤ) else 0) - (if x = a + 2 then (1:ℤ) else 0)) := by
    simp only [u1, u2]; decide
  have hcnt : ∀ a x : ZMod 3, x ≠ a →
      (if x = a + 1 then (1:ℕ) else 0) + (if x = a + 2 then (1:ℕ) else 0) = 1 := by
    decide
  have key : ∀ u, deg u = dP u + dM u ∧ reDot u = -2 * (deg u : ℤ) ∧
      imDot u = 2 * ((dP u : ℤ) - (dM u : ℤ)) := by
    intro u
    have hdP : dP u = ∑ w ∈ Finset.univ.filter (fun w : Fin n => adj u w = true),
        (if c w + volt u w = c u + 1 then (1:ℕ) else 0) := by
      simp only [dP]; rw [← Finset.filter_filter, Finset.card_filter]
    have hdM : dM u = ∑ w ∈ Finset.univ.filter (fun w : Fin n => adj u w = true),
        (if c w + volt u w = c u + 2 then (1:ℕ) else 0) := by
      simp only [dM]; rw [← Finset.filter_filter, Finset.card_filter]
    refine ⟨?_, ?_, ?_⟩
    · rw [hdP, hdM, ← Finset.sum_add_distrib]
      simp only [deg]
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl (fun w hw => (hcnt _ _ (hc u w (Finset.mem_filter.1 hw).2)).symm)
    · have h : ∑ w ∈ Finset.univ.filter (fun w : Fin n => adj u w = true),
          (u1 (c u) * u1 (c w + volt u w) + 3 * u2 (c u) * u2 (c w + volt u w)) =
          ∑ w ∈ Finset.univ.filter (fun w : Fin n => adj u w = true), (-2:ℤ) :=
        Finset.sum_congr rfl (fun w hw => hre _ _ (hc u w (Finset.mem_filter.1 hw).2))
      simp only [reDot, S1, S2, deg]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, h, Finset.sum_const,
        nsmul_eq_mul]
      ring
    · have h : ∑ w ∈ Finset.univ.filter (fun w : Fin n => adj u w = true),
          (u1 (c u) * u2 (c w + volt u w) - u2 (c u) * u1 (c w + volt u w)) =
          ∑ w ∈ Finset.univ.filter (fun w : Fin n => adj u w = true),
            2 * ((if c w + volt u w = c u + 1 then (1:ℤ) else 0) -
              (if c w + volt u w = c u + 2 then (1:ℤ) else 0)) :=
        Finset.sum_congr rfl (fun w hw => him _ _ (hc u w (Finset.mem_filter.1 hw).2))
      have hP : (dP u : ℤ) = ∑ w ∈ Finset.univ.filter (fun w : Fin n => adj u w = true),
          (if c w + volt u w = c u + 1 then (1:ℤ) else 0) := by
        rw [hdP]; push_cast; rfl
      have hM : (dM u : ℤ) = ∑ w ∈ Finset.univ.filter (fun w : Fin n => adj u w = true),
          (if c w + volt u w = c u + 2 then (1:ℤ) else 0) := by
        rw [hdM]; push_cast; rfl
      simp only [imDot, S1, S2]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, h, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hP, hM]
  have per : ∀ u : Fin n,
      deg u = dP u + dM u ∧
      reDot u + 2 * (deg u : ℤ) = 0 ∧
      imDot u = 2 * ((dP u : ℤ) - (dM u : ℤ)) ∧
      reDot u * reDot u + 3 * imDot u * imDot u =
        4 * (deg u : ℤ) * (deg u : ℤ) + 12 * ((dP u : ℤ) - (dM u : ℤ)) * ((dP u : ℤ) - (dM u : ℤ)) ∧
      (deg u % 2 = 1 → imDot u ≠ 0 ∧ 4 ≤ imDot u * imDot u ∧ 12 ≤ 3 * imDot u * imDot u) := by
    intro u
    obtain ⟨h1, h2, h3⟩ := key u
    refine ⟨h1, by rw [h2]; ring, h3, by rw [h2, h3]; ring, fun hd => ?_⟩
    have hne : (dP u : ℤ) - (dM u : ℤ) ≠ 0 := by omega
    have hpos : 0 < ((dP u : ℤ) - (dM u : ℤ)) * ((dP u : ℤ) - (dM u : ℤ)) :=
      mul_self_pos.mpr hne
    rw [h3]
    refine ⟨by omega, by nlinarith, by nlinarith⟩
  refine ⟨per, fun hodd => ?_⟩
  calc 12 * (n : ℤ) = ∑ _u : Fin n, (12:ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun u _ => ((per u).2.2.2.2 (hodd u)).2.2
