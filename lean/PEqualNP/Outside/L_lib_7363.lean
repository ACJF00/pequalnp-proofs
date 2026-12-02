import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7363_aux

open Matrix

variable {K : Type} [Field K]

def c3 (c : Fin 3) : K := if c = (0 : Fin 3) then (0 : K) else if c = (1 : Fin 3) then (1 : K) else (2 : K)

def Fm (n : ℕ) (s : K) : Matrix (Fin n → Fin 3) (Fin n ⊕ (Unit ⊕ Fin n)) K :=
  Matrix.of fun x i => Sum.elim (fun u => s * c3 (x u))
    (Sum.elim (fun _ => (1 : K)) (fun u => c3 (x u) ^ 2)) i

def pt (n : ℕ) (u : Fin n) (t : Fin 3) : Fin n → Fin 3 := fun w => if w = u then t else 0

def Lm (n : ℕ) (s : K) : Matrix (Fin n ⊕ (Unit ⊕ Fin n)) (Fin n → Fin 3) K :=
  Matrix.of fun i x => Sum.elim
    (fun u => (if x = pt n u 2 then s else 0) - (if x = pt n u 1 then s else 0))
    (Sum.elim (fun _ => if x = (fun _ => 0) then (1 : K) else 0)
      (fun u => (if x = (fun _ => 0) then (-1 : K) else 0) - (if x = pt n u 1 then (1 : K) else 0)
        - (if x = pt n u 2 then (1 : K) else 0))) i

theorem pt_ne_zero (n : ℕ) (u : Fin n) (t : Fin 3) (ht : t ≠ 0) :
    (fun _ => (0 : Fin 3)) ≠ pt n u t := by
  intro h
  have := congrFun h u
  simp [pt] at this
  exact ht this.symm

theorem pt12 (n : ℕ) (u : Fin n) : pt n u 1 ≠ pt n u 2 := by
  intro h
  have := congrFun h u
  simp [pt] at this

theorem LF (h3 : (3 : K) = 0) (n : ℕ) (s : K) (hs : s * s = 1) :
    Lm n s * Fm n s = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Lm, Matrix.of_apply]
  rcases i with u | (_ | u) <;>
    simp only [Sum.elim_inl, Sum.elim_inr, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  all_goals rcases j with w | (_ | w)
  all_goals simp [Fm, pt, c3, Matrix.one_apply]
  all_goals (try by_cases hw : w = u)
  all_goals (try simp_all)
  all_goals first
    | (exact fun h => hw h.symm)
    | ring1
    | (linear_combination hs)
    | (linear_combination (-1 : K) * h3)
    | (linear_combination (-2 : K) * h3)
    | (linear_combination (-s) * h3)
    | (linear_combination s * h3)
    | (linear_combination hs + (-1 : K) * h3)
    | (linear_combination hs + s * s * h3)
    | (linear_combination (-2 : K) * hs + (-1 : K) * h3)
    | (linear_combination (2 : K) * hs + (1 : K) * h3)
    | (linear_combination (-1 : K) * hs + (-1 : K) * h3)
    | (linear_combination (1 : K) * hs + (1 : K) * h3)
    | (linear_combination (-2 : K) * hs + (1 : K) * h3)
    | (linear_combination (2 : K) * hs + (-1 : K) * h3)
    | (linear_combination (-1 : K) * hs + (1 : K) * h3)
    | (linear_combination (2 : K) * hs)
    | (linear_combination (-2 : K) * hs)
    | (linear_combination (-1 : K) * hs)

theorem finrank_prod_sub {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W] (p : Submodule K V) (q : Submodule K W) :
    Module.finrank K (p.prod q) = Module.finrank K p + Module.finrank K q := by
  let f : (p × q) →ₗ[K] (p.prod q) :=
    LinearMap.codRestrict (p.prod q) (p.subtype.prodMap q.subtype) (fun x => ⟨x.1.2, x.2.2⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have h := congrArg Subtype.val hab
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · intro y
      exact ⟨(⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩), rfl⟩
  rw [← (LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_prod]

theorem rank_fromBlocks_diag {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m']
    [Fintype n'] (A : Matrix m n K) (D : Matrix m' n' K) :
    (fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  have key : (fromBlocks A 0 0 D).mulVecLin =
      ((LinearEquiv.sumArrowLequivProdArrow m m' K K).symm.toLinearMap ∘ₗ
        (A.mulVecLin.prodMap D.mulVecLin)) ∘ₗ
        (LinearEquiv.sumArrowLequivProdArrow n n' K K).toLinearMap := by
    apply LinearMap.ext
    intro v
    funext i
    rcases i with i | i <;>
      simp [LinearEquiv.sumArrowLequivProdArrow, mulVec, dotProduct]
  unfold Matrix.rank
  rw [key, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, LinearMap.range_comp,
    LinearEquiv.finrank_map_eq, LinearMap.range_prodMap, finrank_prod_sub]

def Nm (p q : ℕ) (r : Fin p → K) (c : Fin q → K) (S : K) :
    Matrix (Unit ⊕ Fin p) (Unit ⊕ Fin q) K :=
  fromBlocks (Matrix.of fun _ _ => S) (Matrix.of fun _ v => -c v) (Matrix.of fun u _ => -r u) 0

theorem rank_one_entry {m n : Type} [Fintype n] (N : Matrix m n K) (i : m) (j : n)
    (h : N i j ≠ 0) : 1 ≤ N.rank := by
  have h1 := rank_submatrix_le N (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  have h2 : (N.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).rank = 1 := by
    have h' : (N.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det ≠ 0 := by
      simpa [det_fin_one] using h
    have := rank_of_det_ne_zero h'
    simpa using this
  omega

theorem rank_two_entry {m n : Type} [Fintype n] (N : Matrix m n K) (i i' : m) (j j' : n)
    (h : N i j * N i' j' - N i j' * N i' j ≠ 0) : 2 ≤ N.rank := by
  have h1 := rank_submatrix_le N ![i, i'] ![j, j']
  have h2 : (N.submatrix ![i, i'] ![j, j']).rank = 2 := by
    have h' : (N.submatrix ![i, i'] ![j, j']).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simpa using h
    have := rank_of_det_ne_zero h'
    simpa using this
  omega

theorem rank_le_fin {m n : Type} [Fintype n] (k : ℕ) (N : Matrix m n K)
    (X : Matrix m (Fin k) K) (Y : Matrix (Fin k) n K) (h : N = X * Y) : N.rank ≤ k := by
  rw [h]
  exact (rank_mul_le_left X Y).trans ((rank_le_card_width X).trans (by simp))

open Classical in
theorem rankN (p q : ℕ) (r : Fin p → K) (c : Fin q → K) (S : K)
    (hS : S = ∑ u, r u) (hS' : S = ∑ v, c v) :
    (Nm p q r c S).rank = (if ∃ u, r u ≠ 0 then 1 else 0) + (if ∃ v, c v ≠ 0 then 1 else 0) := by
  by_cases hr : ∃ u, r u ≠ 0 <;> by_cases hc : ∃ v, c v ≠ 0 <;> simp only [hr, hc, ite_true,
    ite_false]
  · obtain ⟨u, hu⟩ := hr
    obtain ⟨v, hv⟩ := hc
    apply le_antisymm
    · apply rank_le_fin 2 _
        (Matrix.of fun i k => if k = 0 then Sum.elim (fun _ => (1 : K)) (fun _ => 0) i
          else Sum.elim (fun _ => (0 : K)) (fun u => -r u) i)
        (Matrix.of fun k j => if k = 0 then Sum.elim (fun _ => S) (fun v => -c v) j
          else Sum.elim (fun _ => (1 : K)) (fun _ => 0) j)
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp only [Matrix.mul_apply, Matrix.of_apply] <;>
        simp [Nm, Fin.sum_univ_two]
    · apply rank_two_entry _ (Sum.inl ()) (Sum.inr u) (Sum.inl ()) (Sum.inr v)
      simp [Nm]
      exact ⟨hv, hu⟩
  · simp only [not_exists, not_not] at hc
    have hS0 : S = 0 := by rw [hS']; simp [hc]
    obtain ⟨u, hu⟩ := hr
    apply le_antisymm
    · apply rank_le_fin 1 _
        (Matrix.of fun i _ => Sum.elim (fun _ => (0 : K)) (fun u => -r u) i)
        (Matrix.of fun _ j => Sum.elim (fun _ => (1 : K)) (fun _ => 0) j)
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp only [Matrix.mul_apply, Matrix.of_apply] <;>
        simp [Nm, hS0, hc]
    · apply rank_one_entry _ (Sum.inr u) (Sum.inl ())
      simp [Nm]
      exact hu
  · simp only [not_exists, not_not] at hr
    have hS0 : S = 0 := by rw [hS]; simp [hr]
    obtain ⟨v, hv⟩ := hc
    apply le_antisymm
    · apply rank_le_fin 1 _
        (Matrix.of fun i _ => Sum.elim (fun _ => (1 : K)) (fun _ => 0) i)
        (Matrix.of fun _ j => Sum.elim (fun _ => (0 : K)) (fun v => -c v) j)
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp only [Matrix.mul_apply, Matrix.of_apply] <;>
        simp [Nm, hS0, hr]
    · apply rank_one_entry _ (Sum.inl ()) (Sum.inr v)
      simp [Nm]
      exact hv
  · simp only [not_exists, not_not] at hr hc
    have hS0 : S = 0 := by rw [hS]; simp [hr]
    have : Nm p q r c S = 0 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [Nm, hS0, hr, hc]
    rw [this, rank_zero]

theorem eq_c3 (h3 : (3 : K) = 0) (a b : Fin 3) :
    (1 : K) - (c3 a - c3 b) * (c3 a - c3 b) = if a = b then (1 : K) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [c3] <;>
    first
    | (linear_combination h3)
    | (linear_combination (-1 : K) * h3)
    | ring

theorem M_fact (h3 : (3 : K) = 0) (p q : ℕ) (A : Matrix (Fin p) (Fin q) K) :
    (Matrix.of fun (x : Fin p → Fin 3) (y : Fin q → Fin 3) =>
        ∑ u : Fin p, ∑ v : Fin q, A u v * ((1 : K) - (c3 (x u) - c3 (y v)) * (c3 (x u) - c3 (y v))))
      = Fm p (1 : K) * fromBlocks A 0 0 (Nm p q (fun u => ∑ v, A u v) (fun v => ∑ u, A u v)
          (∑ u, ∑ v, A u v)) * (Fm q (-1 : K))ᵀ := by
  ext x y
  have e : ∀ a b : K, (1 : K) - (a - b) * (a - b) = 1 - a ^ 2 - b ^ 2 - a * b := by
    intro a b; linear_combination (a * b) * h3
  simp only [e]
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fm, Nm, of_apply, transpose_apply,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton]
  simp only [Matrix.zero_apply, mul_zero, add_zero,
    Finset.sum_const_zero, zero_add, one_mul, mul_one]
  have swap : ∀ g : Fin q → Fin p → K, ∑ v, ∑ u, g v u = ∑ u, ∑ v, g v u :=
    fun g => Finset.sum_comm
  simp only [Finset.sum_mul, swap]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul, swap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

end PEqualNP.Outside.L_lib_7363_aux

open Matrix PEqualNP.Outside.L_lib_7363_aux in
theorem PEqualNP.Outside.L_lib_7363 : ∀ (K : Type) [Field K], (3 : K) = (0 : K) →
  let col3 (c : Fin 3) : K :=
    if c = (0 : Fin 3) then (0 : K) else if c = (1 : Fin 3) then (1 : K) else (2 : K)
  let eqInd (a b : K) : K :=
    (1 : K) - (a - b) * (a - b)
  (∀ a b : Fin 3, eqInd (col3 a) (col3 b) = if a = b then (1 : K) else (0 : K)) ∧
  (∀ (p q : ℕ) (A : Matrix (Fin p) (Fin q) K),
    let rowSum (u : Fin p) : K :=
      (Finset.univ : Finset (Fin q)).sum (fun v : Fin q => A u v)
    let colSum (v : Fin q) : K :=
      (Finset.univ : Finset (Fin p)).sum (fun u : Fin p => A u v)
    let M : Matrix (Fin p → Fin 3) (Fin q → Fin 3) K :=
      Matrix.of (fun (x : Fin p → Fin 3) (y : Fin q → Fin 3) =>
        (Finset.univ : Finset (Fin p)).sum (fun u : Fin p =>
          (Finset.univ : Finset (Fin q)).sum (fun v : Fin q =>
            A u v * eqInd (col3 (x u)) (col3 (y v)))))
    ((∀ u : Fin p, rowSum u = (0 : K)) → (∀ v : Fin q, colSum v = (0 : K)) →
      Matrix.rank M = Matrix.rank A) ∧
    ((∃ u : Fin p, rowSum u ≠ (0 : K)) → (∀ v : Fin q, colSum v = (0 : K)) →
      Matrix.rank M = Matrix.rank A + 1) ∧
    ((∀ u : Fin p, rowSum u = (0 : K)) → (∃ v : Fin q, colSum v ≠ (0 : K)) →
      Matrix.rank M = Matrix.rank A + 1) ∧
    ((∃ u : Fin p, rowSum u ≠ (0 : K)) → (∃ v : Fin q, colSum v ≠ (0 : K)) →
      Matrix.rank M = Matrix.rank A + 2) ∧
    (∀ (kL kR : ℕ) (sL : Fin kL → Fin p → Fin 3) (sR : Fin kR → Fin q → Fin 3),
      let Msub : Matrix (Fin kL) (Fin kR) K :=
        Matrix.of (fun (i : Fin kL) (j : Fin kR) => M (sL i) (sR j))
      Matrix.rank Msub ≤ Matrix.rank M)) := by
  intro K _ h3 col3 eqInd
  classical
  refine ⟨fun a b => eq_c3 h3 a b, ?_⟩
  intro p q A rowSum colSum M
  have hMdef : M = Fm p (1 : K) * fromBlocks A 0 0 (Nm p q (fun u => ∑ v, A u v)
      (fun v => ∑ u, A u v) (∑ u, ∑ v, A u v)) * (Fm q (-1 : K))ᵀ := M_fact h3 p q A
  have hrk : M.rank = A.rank + ((if ∃ u, rowSum u ≠ 0 then 1 else 0) +
      (if ∃ v, colSum v ≠ 0 then 1 else 0)) := by
    have hBr : (fromBlocks A 0 0 (Nm p q (fun u => ∑ v, A u v)
        (fun v => ∑ u, A u v) (∑ u, ∑ v, A u v))).rank =
        A.rank + ((if ∃ u, rowSum u ≠ 0 then 1 else 0) +
        (if ∃ v, colSum v ≠ 0 then 1 else 0)) := by
      rw [rank_fromBlocks_diag, rankN]
      · rfl
      · exact Finset.sum_comm
    rw [← hBr]
    apply le_antisymm
    · rw [hMdef]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    · have : fromBlocks A 0 0 (Nm p q (fun u => ∑ v, A u v)
          (fun v => ∑ u, A u v) (∑ u, ∑ v, A u v)) =
          Lm p (1 : K) * M * (Lm q (-1 : K))ᵀ := by
        rw [hMdef, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul,
          LF h3 q (-1) (by ring), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          LF h3 p 1 (by ring)]
        simp
      rw [this]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h2
    rw [hrk]
    simp_all
  · intro h1 h2
    rw [hrk]
    simp_all
  · intro h1 h2
    rw [hrk]
    simp_all
  · intro h1 h2
    rw [hrk]
    simp_all
  · intro kL kR sL sR Msub
    exact rank_submatrix_le M sL sR
