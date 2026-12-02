import Mathlib.RingTheory.Valuation.ValuationSubring
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_168 : ∀ (K : Type) [Field K] (O : ValuationSubring K) (a b c : K), a * b * c = 1 → (a ∈ O.nonunits ∨ b ∈ O.nonunits ∨ c ∈ O.nonunits) → (a ∉ O ∨ b ∉ O ∨ c ∉ O) := by
  intro K _ O a b c h hn
  by_contra hc
  push_neg at hc
  obtain ⟨ha, hb, hc⟩ := hc
  have va := (O.valuation_le_one_iff a).2 ha
  have vb := (O.valuation_le_one_iff b).2 hb
  have vc := (O.valuation_le_one_iff c).2 hc
  have h1 : O.valuation (a * b * c) = 1 := by rw [h, map_one]
  rw [map_mul, map_mul] at h1
  rcases hn with hn | hn | hn <;> rw [ValuationSubring.mem_nonunits_iff] at hn
  · have : O.valuation a * O.valuation b * O.valuation c ≤ O.valuation a * 1 * 1 :=
      mul_le_mul' (mul_le_mul' le_rfl vb) vc
    rw [h1, mul_one, mul_one] at this
    exact absurd hn (not_lt.2 this)
  · have : O.valuation a * O.valuation b * O.valuation c ≤ 1 * O.valuation b * 1 :=
      mul_le_mul' (mul_le_mul' va le_rfl) vc
    rw [h1, mul_one, one_mul] at this
    exact absurd hn (not_lt.2 this)
  · have : O.valuation a * O.valuation b * O.valuation c ≤ 1 * 1 * O.valuation c :=
      mul_le_mul' (mul_le_mul' va vb) le_rfl
    rw [h1, mul_one, one_mul] at this
    exact absurd hn (not_lt.2 this)
