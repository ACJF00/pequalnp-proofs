import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7390_aux

def sg (c : ZMod 7 → Fin 3) (i : ZMod 7) : ℤ := if c (i - 1) = c (i + 1) then 1 else -1

def vec (a : Fin 7 → Fin 3) : ZMod 7 → Fin 3 := a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem key0 : ∀ a0 a1 a2 a3 a4 a5 a6 : Fin 3,
    (∀ i : ZMod 7, vec ![a0, a1, a2, a3, a4, a5, a6] i ≠ vec ![a0, a1, a2, a3, a4, a5, a6] (i + 1)) →
    (∑ i, sg (vec ![a0, a1, a2, a3, a4, a5, a6]) i) ^ 2
      + 2 * ∑ i, sg (vec ![a0, a1, a2, a3, a4, a5, a6]) i - 3 = 0 := by
  decide

theorem key (c : ZMod 7 → Fin 3) (hc : ∀ i, c i ≠ c (i + 1)) :
    (∑ i, sg c i) ^ 2 + 2 * ∑ i, sg c i - 3 = 0 := by
  have hcv : c = vec ![c 0, c 1, c 2, c 3, c 4, c 5, c 6] := by
    funext i; fin_cases i <;> rfl
  have h := key0 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
  rw [← hcv] at h
  exact h hc

end PEqualNP.Outside.L_lib_7390_aux

open PEqualNP.Outside.L_lib_7390_aux in
theorem PEqualNP.Outside.L_lib_7390 : ¬ (∃ (n : ℕ) (cs : Fin n → ZMod 7 → Fin 3),
  0 < n ∧
  (∀ k : Fin n, ∀ i : ZMod 7, cs k i ≠ cs k (i + 1)) ∧
  (∀ i : ZMod 7,
    (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
  (∀ i j : ZMod 7, i ≠ j →
    (Finset.univ : Finset (Fin n)).sum (fun k =>
      (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
      (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0)) := by
  rintro ⟨n, cs, hn, hp, h1, h2⟩
  have hk : ∀ k, (∑ i, sg (cs k) i) ^ 2 + 2 * ∑ i, sg (cs k) i - 3 = 0 :=
    fun k => key (cs k) (hp k)
  have hsq : ∀ k i, sg (cs k) i * sg (cs k) i = 1 := by
    intro k i; unfold sg; split_ifs <;> norm_num
  have A : ∑ k, (∑ i, sg (cs k) i) ^ 2 = 7 * (n : ℤ) := by
    calc ∑ k, (∑ i, sg (cs k) i) ^ 2 = ∑ k, ∑ i, ∑ j, sg (cs k) i * sg (cs k) j := by
          simp only [sq, Finset.sum_mul_sum]
      _ = ∑ i, ∑ j, ∑ k, sg (cs k) i * sg (cs k) j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ _i : ZMod 7, (n : ℤ) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_eq_single i]
          · simp [hsq]
          · intro j _ hji
            exact h2 i j (Ne.symm hji)
          · simp
      _ = 7 * (n : ℤ) := by simp [ZMod.card]
  have B : ∑ k, ∑ i, sg (cs k) i = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun i _ => h1 i)
  have C : ∑ k, ((∑ i, sg (cs k) i) ^ 2 + 2 * ∑ i, sg (cs k) i - 3) = 0 :=
    Finset.sum_eq_zero (fun k _ => hk k)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, A, B] at C
  simp at C
  omega
