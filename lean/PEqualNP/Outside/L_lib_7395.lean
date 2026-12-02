import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing

namespace PEqualNP.Outside.L_lib_7395_aux
open MvPolynomial

noncomputable def mm{n : ℕ} (u v : Fin n) : Fin n →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1

lemma mm_deg {n : ℕ} (u v : Fin n) : (mm u v).degree = 2 := by
  simp [mm, map_add, Finsupp.degree_single]

lemma cadd {R : Type} [CommRing R] {n : ℕ} (m : Fin n →₀ ℕ) (p q : MvPolynomial (Fin n) R) :
    (p + q).coeff m = p.coeff m + q.coeff m := by simp

lemma hz {R : Type} [CommRing R] {n : ℕ} {p : MvPolynomial (Fin n) R} {k : ℕ}
    (hp : p.IsHomogeneous k) (hk : k ≠ 2) (u v : Fin n) :
    p.coeff (mm u v) = 0 :=
  hp.coeff_eq_zero (by rw [mm_deg]; omega)

lemma sq_ne {n : ℕ} (u v a : Fin n) (huv : u.val < v.val) :
    Finsupp.single a 2 ≠ mm u v := by
  intro h
  have h1 := congrArg (fun f => f u) h
  have hne : v ≠ u := fun e => by subst e; omega
  simp only [mm, Finsupp.add_apply, Finsupp.single_apply, ite_eq_left rfl, ite_eq_right hne] at h1
  split_ifs at h1 <;> omega

lemma cross_eq {n : ℕ} (u v a b : Fin n) (huv : u.val < v.val) (hab : a.val < b.val) :
    (Finsupp.single a 1 + Finsupp.single b 1 = mm u v) ↔ (a = u ∧ b = v) := by
  unfold mm
  rw [Finsupp.single_add_single_eq_single_add_single (by norm_num) (by norm_num)]
  constructor
  · rintro (h | ⟨_, h1, h2⟩ | ⟨h, _⟩)
    · exact h
    · subst h1; subst h2; omega
    · omega
  · intro h; exact Or.inl h

lemma coeff_quad {R : Type} [CommRing R] {n : ℕ} (u v a b : Fin n)
    (huv : u.val < v.val) (hab : a.val < b.val) :
    ((X a ^ 2 + X a * X b + X b ^ 2 : MvPolynomial (Fin n) R)).coeff (mm u v) =
      if a = u ∧ b = v then 1 else 0 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X, X, monomial_mul, cadd, cadd,
    coeff_monomial, coeff_monomial, coeff_monomial, ite_eq_right (sq_ne u v a huv),
    ite_eq_right (sq_ne u v b huv)]
  by_cases h : a = u ∧ b = v
  · rw [ite_eq_left ((cross_eq u v a b huv hab).2 h), ite_eq_left h]; simp
  · rw [ite_eq_right (fun e => h ((cross_eq u v a b huv hab).1 e)), ite_eq_right h]; simp

lemma S_hom {R : Type} [CommRing R] {n : ℕ} (f : Fin n → R) :
    ((Finset.univ : Finset (Fin n)).sum (fun w => C (f w) * X w) :
      MvPolynomial (Fin n) R).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun w _ => isHomogeneous_C_mul_X (f w) w)

lemma Q_hom {R : Type} [CommRing R] {n : ℕ} (a b : Fin n) :
    ((X a ^ 2 + X a * X b + X b ^ 2 : MvPolynomial (Fin n) R)).IsHomogeneous 2 := by
  refine ((isHomogeneous_X_pow a 2).add ?_).add (isHomogeneous_X_pow b 2)
  exact (isHomogeneous_X R a).mul (isHomogeneous_X R b)

lemma term1 {R : Type} [CommRing R] {n : ℕ} (u v a b : Fin n)
    (huv : u.val < v.val) (hab : a.val < b.val) (r : R) (f : Fin n → R) :
    ((C r + (Finset.univ : Finset (Fin n)).sum (fun w => C (f w) * X w)) *
      (X a ^ 2 + X a * X b + X b ^ 2 : MvPolynomial (Fin n) R)).coeff (mm u v) =
      if a = u ∧ b = v then r else 0 := by
  rw [add_mul, cadd, coeff_C_mul, coeff_quad u v a b huv hab,
    hz ((S_hom f).mul (Q_hom a b)) (by norm_num)]
  split_ifs <;> simp

lemma term2 {R : Type} [CommRing R] {n : ℕ} (u v a b : Fin n)
    (huv : u.val < v.val) (hab : a.val < b.val) (r : R) (f : Fin n → R) :
    ((C r + (Finset.univ : Finset (Fin n)).sum (fun w => C (f w) * X w)) *
      (X a ^ 2 + X a * X b + X b ^ 2 - 1 : MvPolynomial (Fin n) R)).coeff (mm u v) =
      if a = u ∧ b = v then r else 0 := by
  have hne : mm u v ≠ 0 := by
    intro h; have := mm_deg u v; rw [h] at this; simp at this
  rw [mul_sub, coeff_sub, term1 u v a b huv hab, mul_one, cadd, coeff_C_of_ne_zero hne,
    hz (S_hom f) (by norm_num)]
  simp

lemma qsum1 {R : Type} [CommRing R] {n : ℕ} (u v : Fin n) (q : Fin n → R) :
    ((Finset.univ : Finset (Fin n)).sum (fun w =>
      C (q w) * (X w ^ 3 - (1 : MvPolynomial (Fin n) R)))).coeff (mm u v) = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero (fun w _ => ?_)
  rw [mul_sub, coeff_sub, hz (isHomogeneous_C_mul_X_pow (q w) w 3) (by norm_num),
    mul_one, hz (isHomogeneous_C _ (q w)) (by norm_num), sub_zero]

lemma qsum2 {R : Type} [CommRing R] {n : ℕ} (u v : Fin n) (q : Fin n → R) :
    ((Finset.univ : Finset (Fin n)).sum (fun w =>
      C (q w) * (X w ^ 3 - (X w : MvPolynomial (Fin n) R)))).coeff (mm u v) = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero (fun w _ => ?_)
  rw [mul_sub, coeff_sub, hz (isHomogeneous_C_mul_X_pow (q w) w 3) (by norm_num),
    hz (isHomogeneous_C_mul_X (q w) w) (by norm_num), sub_zero]

lemma dsum {R : Type} [CommRing R] {n : ℕ} (u v : Fin n)
    (P : Fin n → Fin n → Prop) [∀ a b, Decidable (P a b)] (hP : P u v)
    (T : Fin n → Fin n → MvPolynomial (Fin n) R) (c : Fin n → Fin n → R)
    (hT : ∀ a b, P a b → (T a b).coeff (mm u v) = if a = u ∧ b = v then c a b else 0) :
    ((Finset.univ : Finset (Fin n)).sum (fun a =>
      (Finset.univ : Finset (Fin n)).sum (fun b => if P a b then T a b else 0))).coeff
        (mm u v) = c u v := by
  rw [coeff_sum, Finset.sum_eq_single u, coeff_sum, Finset.sum_eq_single v]
  · rw [ite_eq_left hP, hT u v hP, ite_eq_left ⟨rfl, rfl⟩]
  · intro b _ hb
    split_ifs with h
    · rw [hT u b h, ite_eq_right (fun e => hb e.2)]
    · simp
  · simp
  · intro a _ ha
    rw [coeff_sum]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    split_ifs with h
    · rw [hT a b h, ite_eq_right (fun e => ha e.1)]
    · simp
  · simp

lemma rhs {R : Type} [CommRing R] {n : ℕ} (u v : Fin n) (lam : R) :
    (C lam : MvPolynomial (Fin n) R).coeff (mm u v) = 0 :=
  hz (isHomogeneous_C _ lam) (by norm_num) u v

end PEqualNP.Outside.L_lib_7395_aux

open PEqualNP.Outside.L_lib_7395_aux in
theorem PEqualNP.Outside.L_lib_7395 : ∀ (R : Type) [CommRing R] (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u : Fin n, adj u u = false) →
  (∀ u v : Fin n, adj u v = adj v u) →
  ∀ (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) (lam : R),
    let X (v : Fin n) : MvPolynomial (Fin n) R := MvPolynomial.X v
    let C (r : R) : MvPolynomial (Fin n) R := MvPolynomial.C r
    let F1 : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            (C (c u v) +
              (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ))
          else (0 : MvPolynomial (Fin n) R))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v) * (X v ^ (3 : ℕ) - (1 : MvPolynomial (Fin n) R)))
    let F2 : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            (C (c u v) +
              (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ) - (1 : MvPolynomial (Fin n) R))
          else (0 : MvPolynomial (Fin n) R))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v) * (X v ^ (3 : ℕ) - X v))
    (F1 = C lam →
      ∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R)) ∧
    (F2 = C lam →
      ∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R)) := by
  intro R _ n adj _ _ c d q lam X C F1 F2
  constructor
  · intro h u v huv hadj
    have h2 := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff (mm u v)) h
    simp only [F1, X, C] at h2
    rw [cadd, qsum1, add_zero, rhs,
      dsum u v (fun a b => a.val < b.val ∧ adj a b = true) ⟨huv, hadj⟩ _ c
        (fun a b hab => term1 u v a b huv hab.1 (c a b) (d a b))] at h2
    exact h2
  · intro h u v huv hadj
    have h2 := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff (mm u v)) h
    simp only [F2, X, C] at h2
    rw [cadd, qsum2, add_zero, rhs,
      dsum u v (fun a b => a.val < b.val ∧ adj a b = true) ⟨huv, hadj⟩ _ c
        (fun a b hab => term2 u v a b huv hab.1 (c a b) (d a b))] at h2
    exact h2
