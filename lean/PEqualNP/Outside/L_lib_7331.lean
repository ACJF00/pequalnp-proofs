import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7331_aux

theorem key {R : Type} [CommRing R] (h2 : (2 : R) = 0) {n : ℕ} (A : Fin n → R)
    (Q : Fin n → Fin n → R) (x : Fin n → R) :
    Finset.univ.sum (fun j : Fin n => A j * x j) =
      Finset.univ.sum (fun j : Fin n => x j * (A j +
        Finset.univ.sum (fun k : Fin n => (Q j k + Q k j) * x k))) := by
  have e1 : Finset.univ.sum (fun j : Fin n => x j * (A j +
        Finset.univ.sum (fun k : Fin n => (Q j k + Q k j) * x k))) =
      Finset.univ.sum (fun j : Fin n => A j * x j) +
        (Finset.univ.sum (fun j : Fin n => Finset.univ.sum (fun k : Fin n => Q j k * x j * x k)) +
         Finset.univ.sum (fun j : Fin n => Finset.univ.sum (fun k : Fin n => Q k j * x j * x k))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : Finset.univ.sum (fun j : Fin n => Finset.univ.sum (fun k : Fin n => Q k j * x j * x k)) =
      Finset.univ.sum (fun j : Fin n => Finset.univ.sum (fun k : Fin n => Q j k * x j * x k)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2, ← two_mul, h2, zero_mul, add_zero]

end PEqualNP.Outside.L_lib_7331_aux

theorem PEqualNP.Outside.L_lib_7331 : ∀ {R : Type} [CommRing R], (2 : R) = 0 → ∀ (n : ℕ) (A : Fin (n + 1) → Fin n → R) (Q : Fin (n + 1) → Fin n → Fin n → R) (y : Fin (n + 1) → R) (x : Fin n → R), let lin : Fin (n + 1) → R := fun i => Finset.univ.sum (fun j : Fin n => A i j * x j); let quad : Fin (n + 1) → R := fun i => y i + Finset.univ.sum (fun a : Fin n => Finset.univ.sum (fun b : Fin n => Q i a b * x a * x b)); let J : Fin (n + 1) → Fin n → R := fun i j => A i j + Finset.univ.sum (fun k : Fin n => (Q i j k + Q i k j) * x k); let Mf : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of (fun i c => if h : c.val < n then J i ⟨c.val, h⟩ else lin i + quad i); let Mq : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of (fun i c => if h : c.val < n then J i ⟨c.val, h⟩ else quad i); Matrix.det Mf = Matrix.det Mq := by
  intro R _ h2 n A Q y x lin quad J Mf Mq
  have hkey : ∀ i, lin i = Finset.univ.sum (fun j : Fin n => x j * J i j) := fun i =>
    PEqualNP.Outside.L_lib_7331_aux.key h2 (A i) (Q i) x
  let c : Fin (n + 1) → R := fun k => if h : k.val < n then x ⟨k.val, h⟩ else 0
  have hT : Mf.transpose = Mq.transpose.updateRow (Fin.last n)
      (Mq.transpose (Fin.last n) + ∑ k, c k • Mq.transpose k) := by
    ext r i
    rw [Matrix.updateRow_apply]
    by_cases hr : r = Fin.last n
    · subst hr
      simp only [if_true, Matrix.transpose_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Fin.sum_univ_castSucc, Mf, Mq, c, Matrix.of_apply, Fin.val_last,
        lt_irrefl, dite_false, Fin.coe_castSucc, Fin.is_lt, dite_true, zero_mul, add_zero]
      rw [hkey i]
      ring
    · have hlt : r.val < n := by
        rcases Fin.lt_last_iff_ne_last.mpr hr with h
        exact h
      simp only [hr, if_false, Matrix.transpose_apply, Mf, Mq, Matrix.of_apply, hlt, dite_true]
  rw [← Matrix.det_transpose Mf, hT, Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
    Matrix.det_updateRow_sum, Matrix.det_transpose]
  simp [c]
