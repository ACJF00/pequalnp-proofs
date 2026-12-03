import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7688_aux

open MvPolynomial

theorem td_pderiv {R : Type} [CommRing R] {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) R) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  apply Finset.sup_le
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff]
    intro h; apply hm; rw [h, zero_mul]
  have h2 := le_totalDegree h1
  have h3 : ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

theorem pderiv_of_td_zero {R : Type} [CommRing R] {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) R)
    (h : p.totalDegree = 0) : pderiv i p = 0 := by
  rw [totalDegree_eq_zero_iff_eq_C.mp h, pderiv_C]

theorem fold_zero {R : Type} [CommRing R] {n : ℕ} (vs : List (Fin n)) :
    vs.foldl (fun q i => MvPolynomial.pderiv i q) (0 : MvPolynomial (Fin n) R) = 0 := by
  induction vs with
  | nil => rfl
  | cons i vs ih => simp only [List.foldl_cons, map_zero]; exact ih

end PEqualNP.Outside.L_lib_7688_aux

open PEqualNP.Outside.L_lib_7688_aux in
theorem PEqualNP.Outside.L_lib_7688 : ∀ {R : Type} [CommRing R] (n : ℕ) (vs : List (Fin n)) (p : MvPolynomial (Fin n) R),
  p.totalDegree < vs.length →
  vs.foldl (fun q i => MvPolynomial.pderiv i q) p = 0 := by
  intro R _ n vs
  induction vs with
  | nil => intro p h; simp at h
  | cons i vs ih =>
    intro p h
    simp only [List.foldl_cons]
    by_cases h0 : p.totalDegree = 0
    · rw [pderiv_of_td_zero i p h0]; exact fold_zero vs
    · apply ih
      have := td_pderiv i p
      simp only [List.length_cons] at h
      omega
