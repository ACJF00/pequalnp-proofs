import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NoncommRing
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7333_aux

theorem expand4 {S : Type} [Ring S] (a b : S) :
    (1 + a) * (1 + b) * (1 + a) * (1 + b) =
      1 + (a + a) + (b + b) + (a * b + a * b) + (a * b + b * a) + a * a + b * b
        + a * b * a + a * (b * b) + (a * a) * b + b * a * b + a * b * a * b := by
  noncomm_ring

theorem expand2 {S : Type} [Ring S] (a : S) :
    (1 + a) * (1 + a) = 1 + (a + a) + a * a := by
  noncomm_ring

end PEqualNP.Outside.L_lib_7333_aux

open PEqualNP.Outside.L_lib_7333_aux in
theorem PEqualNP.Outside.L_lib_7333 : ∀ {R : Type} [CommRing R], (2 : R) = 0 → ∀ (k : ℕ) (A B : Matrix (Fin k) (Fin k) R), A * A = 0 → B * B = 0 → (∀ x y : R, let MA : Matrix (Fin k) (Fin k) R := 1 + x • A; let MB : Matrix (Fin k) (Fin k) R := 1 + y • B; MA * MA = 1 ∧ MB * MB = 1 ∧ MA * MB * MA * MB = 1 + (x * y) • (A * B + B * A) + (x * x * y) • (A * B * A) + (x * y * y) • (B * A * B) + (x * x * y * y) • (A * B * A * B)) ∧ (A * B * A = 0 → B * A * B = 0 → let C : Matrix (Fin k) (Fin k) R := A * B + B * A; A * C = 0 ∧ C * A = 0 ∧ B * C = 0 ∧ C * B = 0 ∧ C * C = 0) := by
  intro R _ h2 k A B hA hB
  have hdbl : ∀ M : Matrix (Fin k) (Fin k) R, M + M = 0 := by
    intro M
    rw [← two_smul R M, h2, zero_smul]
  refine ⟨?_, ?_⟩
  · intro x y
    have ha : (x • A) * (x • A) = 0 := by
      rw [smul_mul_smul_comm, hA, smul_zero]
    have hb : (y • B) * (y • B) = 0 := by
      rw [smul_mul_smul_comm, hB, smul_zero]
    refine ⟨?_, ?_, ?_⟩
    · show (1 + x • A) * (1 + x • A) = 1
      rw [expand2, hdbl, ha]; simp
    · show (1 + y • B) * (1 + y • B) = 1
      rw [expand2, hdbl, hb]; simp
    · show (1 + x • A) * (1 + y • B) * (1 + x • A) * (1 + y • B) = _
      rw [expand4, hdbl, hdbl, hdbl, ha, hb]
      simp only [add_zero, mul_zero, zero_mul]
      simp only [smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
      have e1 : y * x = x * y := mul_comm y x
      simp only [e1, mul_assoc, mul_left_comm y x]
  · intro hABA hBAB
    have hA' : ∀ M : Matrix (Fin k) (Fin k) R, A * (A * M) = 0 := by
      intro M; rw [← mul_assoc, hA, zero_mul]
    have hB' : ∀ M : Matrix (Fin k) (Fin k) R, B * (B * M) = 0 := by
      intro M; rw [← mul_assoc, hB, zero_mul]
    have hABA' : A * (B * A) = 0 := by rw [← mul_assoc, hABA]
    have hBAB' : B * (A * B) = 0 := by rw [← mul_assoc, hBAB]
    have hABA'' : ∀ M : Matrix (Fin k) (Fin k) R, A * (B * (A * M)) = 0 := by
      intro M; rw [← mul_assoc, ← mul_assoc, hABA, zero_mul]
    have hBAB'' : ∀ M : Matrix (Fin k) (Fin k) R, B * (A * (B * M)) = 0 := by
      intro M; rw [← mul_assoc, ← mul_assoc, hBAB, zero_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [mul_add, add_mul, mul_assoc, hA, hB, hA', hB', hABA', hBAB', hABA'', hBAB'',
        mul_zero, zero_mul, add_zero]
