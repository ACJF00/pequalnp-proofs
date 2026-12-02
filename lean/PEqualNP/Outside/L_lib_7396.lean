import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import PEqualNP.Defs

open MvPolynomial

namespace PEqualNP.Outside.L_lib_7396_aux

theorem X3 {R : Type} [CommRing R] {n : ℕ} (x y z : Fin n) :
    (X x * X y * X z : MvPolynomial (Fin n) R) =
    monomial (Finsupp.single x 1 + Finsupp.single y 1 + Finsupp.single z 1) 1 := by
  simp only [X, monomial_mul, mul_one]

theorem X2 {R : Type} [CommRing R] {n : ℕ} (x y : Fin n) :
    (X x * X y : MvPolynomial (Fin n) R) =
    monomial (Finsupp.single x 1 + Finsupp.single y 1) 1 := by
  simp only [X, monomial_mul, mul_one]

theorem cadd {R : Type} [CommRing R] {n : ℕ} (m : Fin n →₀ ℕ) (p q : MvPolynomial (Fin n) R) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  simp

def coeff {R : Type} [CommRing R] {n : ℕ} (m : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) R) : R :=
  p.coeff m

def Good (R : Type) [CommRing R] {n : ℕ} (m : Fin n →₀ ℕ) : Prop :=
  (0 : Fin n →₀ ℕ) ≠ m ∧ (∀ x, coeff m (X x : MvPolynomial (Fin n) R) = 0) ∧
  (∀ x y, coeff m (X x * X y : MvPolynomial (Fin n) R) = 0) ∧
  (∀ x, coeff m (X x * X x * X x : MvPolynomial (Fin n) R) = 0)

noncomputable def K (R : Type) [CommRing R] {n : ℕ} (m : Fin n →₀ ℕ) (x a b : Fin n) : R :=
  coeff m (X x * X a * X a : MvPolynomial (Fin n) R) +
    coeff m (X x * X a * X b : MvPolynomial (Fin n) R) +
    coeff m (X x * X b * X b : MvPolynomial (Fin n) R)

noncomputable def G {R : Type} [CommRing R] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (d : Fin n → Fin n → Fin n → R) (m : Fin n →₀ ℕ) : R :=
  ∑ a, ∑ b, if a.val < b.val ∧ adj a b = true then ∑ x, d a b x * K R m x a b else 0

theorem coeffF1 {R : Type} [CommRing R] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R)
    (m : Fin n →₀ ℕ) (hm : Good R m) :
    coeff m ((Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            (MvPolynomial.C (c u v) +
              (Finset.univ : Finset (Fin n)).sum (fun w : Fin n =>
                MvPolynomial.C (d u v w) * MvPolynomial.X w)) *
            (MvPolynomial.X u ^ (2 : ℕ) + MvPolynomial.X u * MvPolynomial.X v +
              MvPolynomial.X v ^ (2 : ℕ))
          else (0 : MvPolynomial (Fin n) R))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        MvPolynomial.C (q v) * (MvPolynomial.X v ^ (3 : ℕ) - (1 : MvPolynomial (Fin n) R)))) =
      G adj d m := by
  obtain ⟨h0, h1, h2, h3⟩ := hm
  have h0' : coeff m (1 : MvPolynomial (Fin n) R) = 0 := by
    unfold coeff; rw [MvPolynomial.coeff_one, ite_eq_right h0]
  unfold G K
  unfold coeff at *
  rw [cadd, coeff_sum]
  have hq : (∑ v, C (q v) * (X v ^ (3 : ℕ) - (1 : MvPolynomial (Fin n) R))).coeff m = 0 := by
    rw [coeff_sum]; apply Finset.sum_eq_zero; intro v _
    rw [coeff_C_mul, show (X v ^ (3 : ℕ) - 1 : MvPolynomial (Fin n) R) = X v * X v * X v - 1 by ring,
      coeff_sub, h3, h0']
    simp
  rw [hq, add_zero]
  apply Finset.sum_congr rfl; intro a _
  rw [coeff_sum]
  apply Finset.sum_congr rfl; intro b _
  split_ifs with hab
  · rw [add_mul, Finset.sum_mul, cadd, coeff_C_mul, coeff_sum]
    rw [show (X a ^ (2 : ℕ) + X a * X b + X b ^ (2 : ℕ) : MvPolynomial (Fin n) R) =
      X a * X a + X a * X b + X b * X b by ring]
    rw [cadd, cadd, h2, h2, h2]
    simp only [add_zero, mul_zero, zero_add]
    apply Finset.sum_congr rfl; intro x _
    rw [mul_assoc, coeff_C_mul]
    congr 1
    rw [show (X x * (X a * X a + X a * X b + X b * X b) : MvPolynomial (Fin n) R) =
      X x * X a * X a + X x * X a * X b + X x * X b * X b by ring, cadd, cadd]
  · simp

theorem coeffF2 {R : Type} [CommRing R] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R)
    (m : Fin n →₀ ℕ) (hm : Good R m) :
    coeff m ((Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            (MvPolynomial.C (c u v) +
              (Finset.univ : Finset (Fin n)).sum (fun w : Fin n =>
                MvPolynomial.C (d u v w) * MvPolynomial.X w)) *
            (MvPolynomial.X u ^ (2 : ℕ) + MvPolynomial.X u * MvPolynomial.X v +
              MvPolynomial.X v ^ (2 : ℕ) - (1 : MvPolynomial (Fin n) R))
          else (0 : MvPolynomial (Fin n) R))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        MvPolynomial.C (q v) * (MvPolynomial.X v ^ (3 : ℕ) - MvPolynomial.X v))) =
      G adj d m := by
  obtain ⟨h0, h1, h2, h3⟩ := hm
  have h0' : coeff m (1 : MvPolynomial (Fin n) R) = 0 := by
    unfold coeff; rw [MvPolynomial.coeff_one, ite_eq_right h0]
  unfold G K
  unfold coeff at *
  rw [cadd, coeff_sum]
  have hq : (∑ v, C (q v) * (X v ^ (3 : ℕ) - (X v : MvPolynomial (Fin n) R))).coeff m = 0 := by
    rw [coeff_sum]; apply Finset.sum_eq_zero; intro v _
    rw [coeff_C_mul, show (X v ^ (3 : ℕ) - X v : MvPolynomial (Fin n) R) = X v * X v * X v - X v by ring,
      coeff_sub, h3, h1]
    simp
  rw [hq, add_zero]
  apply Finset.sum_congr rfl; intro a _
  rw [coeff_sum]
  apply Finset.sum_congr rfl; intro b _
  split_ifs with hab
  · rw [add_mul, Finset.sum_mul, cadd, coeff_C_mul, coeff_sum]
    rw [show (X a ^ (2 : ℕ) + X a * X b + X b ^ (2 : ℕ) - 1 : MvPolynomial (Fin n) R) =
      X a * X a + X a * X b + X b * X b - 1 by ring]
    rw [coeff_sub, cadd, cadd, h2, h2, h2, h0']
    simp only [add_zero, mul_zero, zero_add, sub_zero]
    apply Finset.sum_congr rfl; intro x _
    rw [mul_assoc, coeff_C_mul]
    congr 1
    rw [show (X x * (X a * X a + X a * X b + X b * X b - 1) : MvPolynomial (Fin n) R) =
      X x * X a * X a + X x * X a * X b + X x * X b * X b - X x by ring, coeff_sub, cadd,
      cadd, h1, sub_zero]
  · simp

theorem collapse {R : Type} [CommRing R] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (g : Fin n → Fin n → Fin n → R) (u v w : Fin n)
    (hp : u.val < v.val ∧ adj u v = true)
    (h : ∀ a b x, a.val < b.val ∧ adj a b = true → ¬(a = u ∧ b = v ∧ x = w) → g a b x = 0) :
    (∑ a, ∑ b, if a.val < b.val ∧ adj a b = true then ∑ x, g a b x else 0) = g u v w := by
  rw [Finset.sum_eq_single u, Finset.sum_eq_single v, ite_eq_left hp, Finset.sum_eq_single w]
  · intro x _ hx; exact h u v x hp (by tauto)
  · simp
  · intro b _ hb
    split_ifs with hpb
    · exact Finset.sum_eq_zero (fun x _ => h u b x hpb (by tauto))
    · rfl
  · simp
  · intro a _ ha
    apply Finset.sum_eq_zero; intro b _
    split_ifs with hpb
    · exact Finset.sum_eq_zero (fun x _ => h a b x hpb (by tauto))
    · rfl
  · simp

theorem I3 {R : Type} [CommRing R] {n : ℕ} (u v w : Fin n) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (x y z : Fin n)
    (h : coeff (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1)
      (X x * X y * X z : MvPolynomial (Fin n) R) ≠ 0) :
    (x = u ∨ x = v ∨ x = w) ∧ (y = u ∨ y = v ∨ y = w) ∧ (z = u ∨ z = v ∨ z = w) ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  unfold coeff at h
  rw [X3, coeff_monomial] at h
  split_ifs at h with hs
  · have ex := DFunLike.congr_fun hs x
    have ey := DFunLike.congr_fun hs y
    have ez := DFunLike.congr_fun hs z
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at ex ey ez
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hc
      simp only [not_or] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      simp [Ne.symm h1, Ne.symm h2, Ne.symm h3] at ex
    · by_contra hc
      simp only [not_or] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      simp [Ne.symm h1, Ne.symm h2, Ne.symm h3] at ey
    · by_contra hc
      simp only [not_or] at hc
      obtain ⟨h1, h2, h3⟩ := hc
      simp [Ne.symm h1, Ne.symm h2, Ne.symm h3] at ez
    · intro he; subst he
      split_ifs at ex <;> subst_vars <;> simp_all
    · intro he; subst he
      split_ifs at ex <;> subst_vars <;> simp_all
    · intro he; subst he
      split_ifs at ey <;> subst_vars <;> simp_all
  · exact absurd rfl h

theorem I21 {R : Type} [CommRing R] {n : ℕ} (u w : Fin n) (huw : u ≠ w)
    (x y z : Fin n)
    (h : coeff (Finsupp.single u 2 + Finsupp.single w 1)
      (X x * X y * X z : MvPolynomial (Fin n) R) ≠ 0) :
    (x = w ∧ y = u ∧ z = u) ∨ (x = u ∧ y = w ∧ z = u) ∨ (x = u ∧ y = u ∧ z = w) := by
  unfold coeff at h
  rw [X3, coeff_monomial] at h
  split_ifs at h with hs
  · have ex := DFunLike.congr_fun hs x
    have ey := DFunLike.congr_fun hs y
    have ez := DFunLike.congr_fun hs z
    have eu := DFunLike.congr_fun hs u
    have ew := DFunLike.congr_fun hs w
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at ex ey ez eu ew
    have mx : x = u ∨ x = w := by
      by_contra hc
      simp only [not_or] at hc
      obtain ⟨h1, h2⟩ := hc
      simp [Ne.symm h1, Ne.symm h2] at ex
    have my : y = u ∨ y = w := by
      by_contra hc
      simp only [not_or] at hc
      obtain ⟨h1, h2⟩ := hc
      simp [Ne.symm h1, Ne.symm h2] at ey
    have mz : z = u ∨ z = w := by
      by_contra hc
      simp only [not_or] at hc
      obtain ⟨h1, h2⟩ := hc
      simp [Ne.symm h1, Ne.symm h2] at ez
    rcases mx with rfl | rfl <;> rcases my with rfl | rfl <;> rcases mz with rfl | rfl <;>
      simp_all [Ne.symm huw]
  · exact absurd rfl h

theorem good3 (R : Type) [CommRing R] {n : ℕ} (u v w : Fin n) (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) : Good R (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun f => Multiset.card (Finsupp.toMultiset f)) h
    simp at this
  · intro x
    unfold coeff
    rw [coeff_X, ite_eq_right]
    intro h
    have := congrArg (fun f => Multiset.card (Finsupp.toMultiset f)) h
    simp at this
  · intro x y
    unfold coeff
    rw [X2, coeff_monomial, ite_eq_right]
    intro h
    have := congrArg (fun f => Multiset.card (Finsupp.toMultiset f)) h
    simp at this
  · intro x
    by_contra h
    have := (I3 (R := R) u v w huv huw hvw x x x h).2.2.2.1
    exact this rfl

theorem good21 (R : Type) [CommRing R] {n : ℕ} (u w : Fin n) (huw : u ≠ w) :
    Good R (Finsupp.single u 2 + Finsupp.single w 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun f => Multiset.card (Finsupp.toMultiset f)) h
    simp at this
  · intro x
    unfold coeff
    rw [coeff_X, ite_eq_right]
    intro h
    have := congrArg (fun f => Multiset.card (Finsupp.toMultiset f)) h
    simp at this
  · intro x y
    unfold coeff
    rw [X2, coeff_monomial, ite_eq_right]
    intro h
    have := congrArg (fun f => Multiset.card (Finsupp.toMultiset f)) h
    simp at this
  · intro x
    by_contra h
    rcases I21 (R := R) u w huw x x x h with h | h | h
    · exact huw (h.2.1.symm.trans h.1)
    · exact huw (h.1.symm.trans h.2.1)
    · exact huw (h.2.1.symm.trans h.2.2)

theorem k3zero {R : Type} [CommRing R] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (u v w a b x : Fin n) (hne : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (huv : u.val < v.val) (hab : a.val < b.val) (hadjab : adj a b = true)
    (nwu : adj w u = false) (nwv : adj w v = false) (nuw : adj u w = false)
    (nvw : adj v w = false) (hn : ¬(a = u ∧ b = v ∧ x = w)) :
    K R (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) x a b = 0 := by
  unfold K
  have e1 : coeff (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1)
      (X x * X a * X a : MvPolynomial (Fin n) R) = 0 := by
    by_contra h; exact (I3 u v w hne (Ne.symm hwu) (Ne.symm hwv) x a a h).2.2.2.2.2 rfl
  have e3 : coeff (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1)
      (X x * X b * X b : MvPolynomial (Fin n) R) = 0 := by
    by_contra h; exact (I3 u v w hne (Ne.symm hwu) (Ne.symm hwv) x b b h).2.2.2.2.2 rfl
  have e2 : coeff (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1)
      (X x * X a * X b : MvPolynomial (Fin n) R) = 0 := by
    by_contra h
    obtain ⟨mx, ma, mb, h1, h2, h3⟩ := I3 u v w hne (Ne.symm hwu) (Ne.symm hwv) x a b h
    rcases ma with rfl | rfl | rfl <;> rcases mb with rfl | rfl | rfl <;>
      rcases mx with rfl | rfl | rfl <;> first | omega | simp_all
  rw [e1, e2, e3]; simp

theorem case1 {R : Type} [CommRing R] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (d : Fin n → Fin n → Fin n → R) (P : ∀ m, Good R m → G adj d m = 0)
    (u v w : Fin n) (huv : u.val < v.val) (hadj : adj u v = true) (hwu : w ≠ u) (hwv : w ≠ v)
    (nwu : adj w u = false) (nwv : adj w v = false) (nuw : adj u w = false)
    (nvw : adj v w = false) : d u v w = 0 := by
  have hne : u ≠ v := fun h => by subst h; omega
  have hside : ∀ a b x, a.val < b.val ∧ adj a b = true → ¬(a = u ∧ b = v ∧ x = w) →
      d a b x * K R (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) x a b = 0 := by
    intro a b x hab hn
    rw [k3zero adj u v w a b x hne hwu hwv huv hab.1 hab.2 nwu nwv nuw nvw hn, mul_zero]
  have hc : G adj d (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) =
      d u v w * K R (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) w u v :=
    collapse adj (fun a b x => d a b x *
      K R (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) x a b) u v w
      ⟨huv, hadj⟩ hside
  have hG := P _ (good3 R u v w hne (Ne.symm hwu) (Ne.symm hwv))
  rw [hc] at hG
  unfold K at hG
  have e1 : coeff (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1)
      (X w * X u * X u : MvPolynomial (Fin n) R) = 0 := by
    by_contra h; exact (I3 u v w hne (Ne.symm hwu) (Ne.symm hwv) w u u h).2.2.2.2.2 rfl
  have e3 : coeff (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1)
      (X w * X v * X v : MvPolynomial (Fin n) R) = 0 := by
    by_contra h; exact (I3 u v w hne (Ne.symm hwu) (Ne.symm hwv) w v v h).2.2.2.2.2 rfl
  have e2 : coeff (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1)
      (X w * X u * X v : MvPolynomial (Fin n) R) = 1 := by
    unfold coeff
    rw [X3, coeff_monomial, ite_eq_left (by abel)]
  rw [e1, e2, e3] at hG
  simpa using hG

theorem i21one {R : Type} [CommRing R] {n : ℕ} (u w : Fin n) :
    coeff (Finsupp.single u 2 + Finsupp.single w 1) (X w * X u * X u : MvPolynomial (Fin n) R) = 1 := by
  unfold coeff
  rw [X3, coeff_monomial, ite_eq_left]
  rw [add_assoc, ← Finsupp.single_add]
  exact add_comm _ _

theorem final {R : Type} [CommRing R] {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v : Fin n, adj u v = adj v u)
    (htri : ∀ u v w : Fin n, adj u v = true → adj v w = true → adj u w = false)
    (hc4 : ∀ a b1 b2 c0 : Fin n, a ≠ c0 → adj a b1 = true → adj b1 c0 = true →
      adj a b2 = true → adj b2 c0 = true → b1 = b2)
    (d : Fin n → Fin n → Fin n → R) (P : ∀ m, Good R m → G adj d m = 0) :
    ∀ u v w : Fin n, u.val < v.val → adj u v = true → w ≠ u → w ≠ v → d u v w = (0 : R) := by
  have C1 : ∀ u v w : Fin n, u.val < v.val → adj u v = true → w ≠ u → w ≠ v →
      adj w u = false → adj w v = false → d u v w = 0 := by
    intro u v w huv hadj hwu hwv nwu nwv
    exact case1 adj d P u v w huv hadj hwu hwv nwu nwv (by rw [hsym]; exact nwu)
      (by rw [hsym]; exact nwv)
  intro u v w huv hadj hwu hwv
  have hne : u ≠ v := fun h => by subst h; omega
  cases hwu' : adj w u <;> cases hwv' : adj w v
  · exact C1 u v w huv hadj hwu hwv hwu' hwv'
  · -- path u - v - w
    have huw : u ≠ w := Ne.symm hwu
    have nuw : adj u w = false := by rw [hsym]; exact hwu'
    have hvw : adj v w = true := by rw [hsym]; exact hwv'
    have hside : ∀ a b x, a.val < b.val ∧ adj a b = true → ¬(a = u ∧ b = v ∧ x = w) →
        d a b x * K R (Finsupp.single u 2 + Finsupp.single w 1) x a b = 0 := by
      intro a b x hab hn
      obtain ⟨hab, hadjab⟩ := hab
      have hab' : a ≠ b := fun h => by subst h; omega
      unfold K
      rw [mul_add, mul_add]
      have t1 : d a b x * coeff (Finsupp.single u 2 + Finsupp.single w 1)
          (X x * X a * X a : MvPolynomial (Fin n) R) = 0 := by
        by_cases hI : coeff (Finsupp.single u 2 + Finsupp.single w 1)
            (X x * X a * X a : MvPolynomial (Fin n) R) = 0
        · rw [hI, mul_zero]
        rcases I21 u w huw x a a hI with ⟨h1, h2, -⟩ | ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
        · rw [h2] at hab hadjab
          have hbv : b ≠ v := fun h => hn ⟨h2, h, h1⟩
          have hwb : w ≠ b := by
            intro hwb; rw [← hwb, nuw] at hadjab; exact absurd hadjab (by decide)
          have nwb : adj w b = false := by
            cases hh : adj w b
            · rfl
            · exfalso
              exact hbv (hc4 u v b w huw hadj hvw hadjab (by rw [hsym]; exact hh)).symm
          rw [h1, h2, C1 u b w hab hadjab hwu hwb hwu' nwb, zero_mul]
        · exact absurd (h2.symm.trans h3) (Ne.symm huw)
        · exact absurd (h3.symm.trans h2) (Ne.symm huw)
      have t2 : d a b x * coeff (Finsupp.single u 2 + Finsupp.single w 1)
          (X x * X a * X b : MvPolynomial (Fin n) R) = 0 := by
        by_cases hI : coeff (Finsupp.single u 2 + Finsupp.single w 1)
            (X x * X a * X b : MvPolynomial (Fin n) R) = 0
        · rw [hI, mul_zero]
        exfalso
        rcases I21 u w huw x a b hI with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
        · exact hab' (h2.trans h3.symm)
        · rw [h2, h3, hwu'] at hadjab; exact absurd hadjab (by decide)
        · rw [h2, h3, nuw] at hadjab; exact absurd hadjab (by decide)
      have t3 : d a b x * coeff (Finsupp.single u 2 + Finsupp.single w 1)
          (X x * X b * X b : MvPolynomial (Fin n) R) = 0 := by
        by_cases hI : coeff (Finsupp.single u 2 + Finsupp.single w 1)
            (X x * X b * X b : MvPolynomial (Fin n) R) = 0
        · rw [hI, mul_zero]
        rcases I21 u w huw x b b hI with ⟨h1, h2, -⟩ | ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
        · rw [h2] at hab hadjab
          have hwa : w ≠ a := by
            intro hwa; rw [← hwa, hwu'] at hadjab; exact absurd hadjab (by decide)
          have nwa : adj w a = false := by
            cases hh : adj w a
            · rfl
            · exfalso
              have := hc4 u v a w huw hadj hvw (by rw [hsym]; exact hadjab)
                (by rw [hsym]; exact hh)
              subst this; omega
          rw [h1, h2, C1 a u w hab hadjab hwa hwu nwa hwu', zero_mul]
        · exact absurd (h2.symm.trans h3) (Ne.symm huw)
        · exact absurd (h3.symm.trans h2) (Ne.symm huw)
      rw [t1, t2, t3]; simp
    have hc : G adj d (Finsupp.single u 2 + Finsupp.single w 1) =
        d u v w * K R (Finsupp.single u 2 + Finsupp.single w 1) w u v :=
      collapse adj (fun a b x => d a b x *
        K R (Finsupp.single u 2 + Finsupp.single w 1) x a b) u v w ⟨huv, hadj⟩ hside
    have hG := P _ (good21 R u w huw)
    rw [hc] at hG
    unfold K at hG
    have e2 : coeff (Finsupp.single u 2 + Finsupp.single w 1)
        (X w * X u * X v : MvPolynomial (Fin n) R) = 0 := by
      by_contra hI
      rcases I21 u w huw w u v hI with ⟨-, -, h3⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
      · exact hne h3.symm
      · exact hwu h1
      · exact hwu h1
    have e3 : coeff (Finsupp.single u 2 + Finsupp.single w 1)
        (X w * X v * X v : MvPolynomial (Fin n) R) = 0 := by
      by_contra hI
      rcases I21 u w huw w v v hI with ⟨-, h2, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
      · exact hne h2.symm
      · exact hwu h1
      · exact hwu h1
    rw [i21one, e2, e3] at hG
    simpa using hG
  · -- path w - u - v
    have hvw : v ≠ w := Ne.symm hwv
    have nvw : adj v w = false := by rw [hsym]; exact hwv'
    have huw : adj u w = true := by rw [hsym]; exact hwu'
    have hside : ∀ a b x, a.val < b.val ∧ adj a b = true → ¬(a = u ∧ b = v ∧ x = w) →
        d a b x * K R (Finsupp.single v 2 + Finsupp.single w 1) x a b = 0 := by
      intro a b x hab hn
      obtain ⟨hab, hadjab⟩ := hab
      have hab' : a ≠ b := fun h => by subst h; omega
      unfold K
      rw [mul_add, mul_add]
      have t1 : d a b x * coeff (Finsupp.single v 2 + Finsupp.single w 1)
          (X x * X a * X a : MvPolynomial (Fin n) R) = 0 := by
        by_cases hI : coeff (Finsupp.single v 2 + Finsupp.single w 1)
            (X x * X a * X a : MvPolynomial (Fin n) R) = 0
        · rw [hI, mul_zero]
        rcases I21 v w hvw x a a hI with ⟨h1, h2, -⟩ | ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
        · rw [h2] at hab hadjab
          have hwb : w ≠ b := by
            intro hwb; rw [← hwb, nvw] at hadjab; exact absurd hadjab (by decide)
          have nwb : adj w b = false := by
            cases hh : adj w b
            · rfl
            · exfalso
              have := hc4 v u b w hvw (by rw [hsym]; exact hadj) huw hadjab
                (by rw [hsym]; exact hh)
              subst this; omega
          rw [h1, h2, C1 v b w hab hadjab hwv hwb hwv' nwb, zero_mul]
        · exact absurd (h2.symm.trans h3) (Ne.symm hvw)
        · exact absurd (h3.symm.trans h2) (Ne.symm hvw)
      have t2 : d a b x * coeff (Finsupp.single v 2 + Finsupp.single w 1)
          (X x * X a * X b : MvPolynomial (Fin n) R) = 0 := by
        by_cases hI : coeff (Finsupp.single v 2 + Finsupp.single w 1)
            (X x * X a * X b : MvPolynomial (Fin n) R) = 0
        · rw [hI, mul_zero]
        exfalso
        rcases I21 v w hvw x a b hI with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
        · exact hab' (h2.trans h3.symm)
        · rw [h2, h3, hwv'] at hadjab; exact absurd hadjab (by decide)
        · rw [h2, h3, nvw] at hadjab; exact absurd hadjab (by decide)
      have t3 : d a b x * coeff (Finsupp.single v 2 + Finsupp.single w 1)
          (X x * X b * X b : MvPolynomial (Fin n) R) = 0 := by
        by_cases hI : coeff (Finsupp.single v 2 + Finsupp.single w 1)
            (X x * X b * X b : MvPolynomial (Fin n) R) = 0
        · rw [hI, mul_zero]
        rcases I21 v w hvw x b b hI with ⟨h1, h2, -⟩ | ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
        · rw [h2] at hab hadjab
          have hau : a ≠ u := fun h => hn ⟨h, h2, h1⟩
          have hwa : w ≠ a := by
            intro hwa; rw [← hwa, hwv'] at hadjab; exact absurd hadjab (by decide)
          have nwa : adj w a = false := by
            cases hh : adj w a
            · rfl
            · exfalso
              exact hau (hc4 v u a w hvw (by rw [hsym]; exact hadj) huw
                (by rw [hsym]; exact hadjab) (by rw [hsym]; exact hh)).symm
          rw [h1, h2, C1 a v w hab hadjab hwa hwv nwa hwv', zero_mul]
        · exact absurd (h2.symm.trans h3) (Ne.symm hvw)
        · exact absurd (h3.symm.trans h2) (Ne.symm hvw)
      rw [t1, t2, t3]; simp
    have hc : G adj d (Finsupp.single v 2 + Finsupp.single w 1) =
        d u v w * K R (Finsupp.single v 2 + Finsupp.single w 1) w u v :=
      collapse adj (fun a b x => d a b x *
        K R (Finsupp.single v 2 + Finsupp.single w 1) x a b) u v w ⟨huv, hadj⟩ hside
    have hG := P _ (good21 R v w hvw)
    rw [hc] at hG
    unfold K at hG
    have e1 : coeff (Finsupp.single v 2 + Finsupp.single w 1)
        (X w * X u * X u : MvPolynomial (Fin n) R) = 0 := by
      by_contra hI
      rcases I21 v w hvw w u u hI with ⟨-, h2, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
      · exact hne h2
      · exact hwv h1
      · exact hwv h1
    have e2 : coeff (Finsupp.single v 2 + Finsupp.single w 1)
        (X w * X u * X v : MvPolynomial (Fin n) R) = 0 := by
      by_contra hI
      rcases I21 v w hvw w u v hI with ⟨-, h2, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
      · exact hne h2
      · exact hwv h1
      · exact hwv h1
    rw [e1, e2, i21one] at hG
    simpa using hG
  · exfalso
    have := htri w u v hwu' hadj
    rw [hwv'] at this
    exact absurd this (by decide)

end PEqualNP.Outside.L_lib_7396_aux

open PEqualNP.Outside.L_lib_7396_aux in
theorem PEqualNP.Outside.L_lib_7396 :
∀ (R : Type) [CommRing R] (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u : Fin n, adj u u = false) →
  (∀ u v : Fin n, adj u v = adj v u) →
  (∀ u v w : Fin n, adj u v = true → adj v w = true → adj u w = false) →
  (∀ a b1 b2 c0 : Fin n, a ≠ c0 → adj a b1 = true → adj b1 c0 = true →
    adj a b2 = true → adj b2 c0 = true → b1 = b2) →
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
      ∀ u v w : Fin n, u.val < v.val → adj u v = true → w ≠ u → w ≠ v → d u v w = (0 : R)) ∧
    (F2 = C lam →
      ∀ u v w : Fin n, u.val < v.val → adj u v = true → w ≠ u → w ≠ v → d u v w = (0 : R)) := by
  intro R _ n adj _hirr hsym htri hc4 c d q lam
  dsimp only
  constructor
  · intro hF
    apply final adj hsym htri hc4 d
    intro m hm
    have h : coeff m _ = coeff m _ := congrArg (coeff m) hF
    rw [coeffF1 adj c d q m hm] at h
    unfold coeff at h
    rw [MvPolynomial.coeff_C, ite_eq_right hm.1] at h
    exact h
  · intro hF
    apply final adj hsym htri hc4 d
    intro m hm
    have h : coeff m _ = coeff m _ := congrArg (coeff m) hF
    rw [coeffF2 adj c d q m hm] at h
    unfold coeff at h
    rw [MvPolynomial.coeff_C, ite_eq_right hm.1] at h
    exact h
