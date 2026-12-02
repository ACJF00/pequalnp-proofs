import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7322_aux

open Finset

theorem ortho (k : ℕ) (A B : Finset (Fin k → Bool))
    (h : ∀ a ∈ A, ∀ b ∈ B, (univ.filter (fun m : Fin k => a m = true ∧ b m = true)).card % 2 = 0) :
    A.card * B.card ≤ 2 ^ k := by
  classical
  let φ : (Fin k → Bool) → (Fin k → ZMod 2) := fun a m => if a m = true then 1 else 0
  have φinj : Function.Injective φ := by
    intro a b hab
    funext m
    have := congr_fun hab m
    simp only [φ] at this
    cases ha : a m <;> cases hb : b m <;> simp_all
  have hdot : ∀ a ∈ A, ∀ b ∈ B, dotProduct (φ a) (φ b) = 0 := by
    intro a ha b hb
    have h1 : dotProduct (φ a) (φ b)
        = ((univ.filter (fun m : Fin k => a m = true ∧ b m = true)).card : ZMod 2) := by
      simp only [dotProduct, φ]
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl (fun m _ => ?_)
      by_cases p : a m = true <;> by_cases q : b m = true <;> simp [p, q]
    rw [h1]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero (h a ha b hb)
    rw [hq, Nat.cast_mul]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
    rw [h2, zero_mul]
  let M : Matrix ↥A (Fin k) (ZMod 2) := fun a m => φ a.1 m
  let W := Submodule.span (ZMod 2) (Set.range M)
  let K := LinearMap.ker M.mulVecLin
  have hrank : M.rank + Module.finrank (ZMod 2) K = k := by
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    simpa [Matrix.rank, Module.finrank_fin_fun] using this
  have hW : Module.finrank (ZMod 2) W = M.rank := (Matrix.rank_eq_finrank_span_row M).symm
  have cardW : Fintype.card W = 2 ^ M.rank := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hW]
  have cardK : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hA : A.card ≤ Fintype.card W := by
    rw [← Fintype.card_coe A]
    refine Fintype.card_le_of_injective
      (fun a => ⟨φ a.1, Submodule.subset_span ⟨a, rfl⟩⟩) ?_
    intro a b hab
    exact Subtype.ext (φinj (congrArg Subtype.val hab))
  have hB : B.card ≤ Fintype.card K := by
    rw [← Fintype.card_coe B]
    refine Fintype.card_le_of_injective
      (fun b => ⟨φ b.1, ?_⟩) ?_
    · rw [LinearMap.mem_ker]
      funext a
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Pi.zero_apply, M]
      exact hdot a.1 a.2 b.1 b.2
    · intro a b hab
      exact Subtype.ext (φinj (congrArg Subtype.val hab))
  calc A.card * B.card ≤ Fintype.card W * Fintype.card K := Nat.mul_le_mul hA hB
    _ = 2 ^ k := by rw [cardW, cardK, ← pow_add, hrank]

theorem fiber_sum (k : ℕ) (S : Finset (Fin k → Bool × Bool))
    (g : (Fin k → Bool × Bool) → (Fin k → Bool)) :
    (∑ s ∈ S, (1 : ℝ) / ((S.filter (fun t => g t = g s)).card : ℝ)) ≤ 2 ^ k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := (univ : Finset (Fin k → Bool)))
    (fun _ _ => Finset.mem_univ _)]
  calc (∑ y : Fin k → Bool, ∑ s ∈ S with g s = y,
        (1 : ℝ) / ((S.filter (fun t => g t = g s)).card : ℝ))
      ≤ ∑ _y : Fin k → Bool, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun y _ => ?_)
        have : ∀ s ∈ S.filter (fun s => g s = y),
            (1 : ℝ) / ((S.filter (fun t => g t = g s)).card : ℝ)
              = 1 / ((S.filter (fun t => g t = y)).card : ℝ) := by
          intro s hs
          rw [(Finset.mem_filter.1 hs).2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
        by_cases h0 : (S.filter (fun t => g t = y)).card = 0
        · simp [h0]
        · have : (0 : ℝ) < ((S.filter (fun t => g t = y)).card : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero h0
          rw [mul_one_div, div_self (ne_of_gt this)]
    _ = 2 ^ k := by simp

theorem mainS (k : ℕ) (S : Finset (Fin k → Bool × Bool))
    (hrect : ∀ s ∈ S, ∀ t ∈ S, ∀ u ∈ S, (∀ m, (s m).2 = (u m).2) → (∀ m, (t m).1 = (u m).1) →
      (fun m => ((s m).1, (t m).2)) ∈ S)
    (hip : ∀ z ∈ S, (univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card % 2 = 0) :
    S.card ^ 2 ≤ 8 ^ k := by
  classical
  let xs : (Fin k → Bool × Bool) → (Fin k → Bool) := fun z m => (z m).1
  let ys : (Fin k → Bool × Bool) → (Fin k → Bool) := fun z m => (z m).2
  let a : (Fin k → Bool × Bool) → ℕ := fun s => (S.filter (fun t => ys t = ys s)).card
  let b : (Fin k → Bool × Bool) → ℕ := fun s => (S.filter (fun t => xs t = xs s)).card
  have hab : ∀ s ∈ S, a s * b s ≤ 2 ^ k := by
    intro s hs
    have e1 : a s = ((S.filter (fun t => ys t = ys s)).image xs).card := by
      rw [Finset.card_image_of_injOn]
      intro t ht t' ht' htt
      have h1 := (Finset.mem_filter.1 ht).2
      have h2 := (Finset.mem_filter.1 ht').2
      funext m
      exact Prod.ext (congr_fun htt m) (by
        have := congr_fun (h1.trans h2.symm) m
        exact this)
    have e2 : b s = ((S.filter (fun t => xs t = xs s)).image ys).card := by
      rw [Finset.card_image_of_injOn]
      intro t ht t' ht' htt
      have h1 := (Finset.mem_filter.1 ht).2
      have h2 := (Finset.mem_filter.1 ht').2
      funext m
      exact Prod.ext (congr_fun (h1.trans h2.symm) m) (congr_fun htt m)
    rw [e1, e2]
    apply ortho
    intro x hx y hy
    obtain ⟨t1, ht1, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨t2, ht2, rfl⟩ := Finset.mem_image.1 hy
    have m1 := Finset.mem_filter.1 ht1
    have m2 := Finset.mem_filter.1 ht2
    have hmem := hrect t1 m1.1 t2 m2.1 s hs (fun m => congr_fun m1.2 m) (fun m => congr_fun m2.2 m)
    exact hip _ hmem
  have hpos : ∀ s ∈ S, 0 < a s ∧ 0 < b s := by
    intro s hs
    exact ⟨Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, rfl⟩⟩,
      Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, rfl⟩⟩⟩
  set c : ℝ := Real.sqrt ((2 : ℝ) ^ k) with hc
  have c0 : 0 ≤ c := Real.sqrt_nonneg _
  have c2 : c ^ 2 = (2 : ℝ) ^ k := Real.sq_sqrt (by positivity)
  have point : ∀ s ∈ S, (1 : ℝ) ≤ c / 2 * (1 / (a s : ℝ) + 1 / (b s : ℝ)) := by
    intro s hs
    obtain ⟨ha, hb⟩ := hpos s hs
    have ha' : (0 : ℝ) < a s := by exact_mod_cast ha
    have hb' : (0 : ℝ) < b s := by exact_mod_cast hb
    have hab' : (a s : ℝ) * b s ≤ c ^ 2 := by
      rw [c2]; exact_mod_cast hab s hs
    have key : 2 * ((a s : ℝ) * b s) ≤ c * (a s + b s) := by
      have h1 : (2 * ((a s : ℝ) * b s)) ^ 2 ≤ (c * (a s + b s)) ^ 2 := by
        nlinarith [sq_nonneg ((a s : ℝ) - b s), mul_pos ha' hb']
      have h2 : 0 ≤ c * (a s + b s) := by positivity
      exact (abs_le_of_sq_le_sq' h1 h2).2
    have : c / 2 * (1 / (a s : ℝ) + 1 / (b s : ℝ)) = c * (a s + b s) / (2 * (a s * b s)) := by
      field_simp
      ring
    rw [this, le_div_iff₀ (by positivity)]
    linarith
  have hsum : (S.card : ℝ) ≤ c / 2 * (∑ s ∈ S, (1 / (a s : ℝ)) + ∑ s ∈ S, (1 / (b s : ℝ))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    have := Finset.sum_le_sum point
    simpa using this
  have f1 := fiber_sum k S ys
  have f2 := fiber_sum k S xs
  have hS : (S.card : ℝ) ≤ c * 2 ^ k := by
    calc (S.card : ℝ) ≤ c / 2 * (∑ s ∈ S, (1 / (a s : ℝ)) + ∑ s ∈ S, (1 / (b s : ℝ))) := hsum
      _ ≤ c / 2 * (2 ^ k + 2 ^ k) := by
        apply mul_le_mul_of_nonneg_left (add_le_add f1 f2) (by positivity)
      _ = c * 2 ^ k := by ring
  have : ((S.card ^ 2 : ℕ) : ℝ) ≤ ((8 ^ k : ℕ) : ℝ) := by
    push_cast
    have h0 : (0 : ℝ) ≤ S.card := by positivity
    calc (S.card : ℝ) ^ 2 ≤ (c * 2 ^ k) ^ 2 := pow_le_pow_left₀ h0 hS 2
      _ = 8 ^ k := by
        rw [mul_pow, c2, ← pow_mul, ← pow_add, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
        ring_nf
  exact_mod_cast this

theorem ip_card (k : ℕ) :
    4 ^ k < 2 * (univ.filter (fun z : Fin k → Bool × Bool =>
      (univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card % 2 = 0)).card := by
  classical
  have hsum : (∑ z : Fin k → Bool × Bool,
      ∏ m : Fin k, (if (z m).1 = true ∧ (z m).2 = true then (-1 : ℤ) else 1)) = 2 ^ k := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (p : Bool × Bool) =>
      if p.1 = true ∧ p.2 = true then (-1 : ℤ) else 1)]
    have h2 : ∀ _m : Fin k, (∑ p : Bool × Bool,
        (if p.1 = true ∧ p.2 = true then (-1 : ℤ) else 1)) = 2 := by
      intro _m
      simp [Fintype.sum_prod_type]
    rw [Finset.prod_congr rfl (fun m _ => h2 m), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hprod : ∀ z : Fin k → Bool × Bool,
      (∏ m : Fin k, (if (z m).1 = true ∧ (z m).2 = true then (-1 : ℤ) else 1))
        = (-1) ^ (univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card := by
    intro z
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp_rw [hprod] at hsum
  have split := Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin k → Bool × Bool))
    (fun z => (univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card % 2 = 0)
    (fun z => (-1 : ℤ) ^ (univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card)
  have ev : ∀ z ∈ univ.filter (fun z : Fin k → Bool × Bool =>
      (univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card % 2 = 0),
      (-1 : ℤ) ^ (univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card = 1 := by
    intro z hz
    exact Even.neg_one_pow (Nat.even_iff.2 (Finset.mem_filter.1 hz).2)
  have od : ∀ z ∈ univ.filter (fun z : Fin k → Bool × Bool =>
      ¬ (univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card % 2 = 0),
      (-1 : ℤ) ^ (univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card = -1 := by
    intro z hz
    exact Odd.neg_one_pow (Nat.odd_iff.2 (by have := (Finset.mem_filter.1 hz).2; omega))
  rw [Finset.sum_congr rfl ev, Finset.sum_congr rfl od] at split
  have tot := Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin k → Bool × Bool))
    (fun z => (univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card % 2 = 0)
    (fun _ => (1 : ℤ))
  have hall : (∑ _z : Fin k → Bool × Bool, (1 : ℤ)) = 4 ^ k := by
    simp [Finset.card_univ, Fintype.card_pi, Fintype.card_prod]
  rw [hall] at tot
  simp only [Finset.sum_const, smul_neg, nsmul_eq_mul, mul_one] at split tot
  rw [hsum] at split
  have h2 : (0 : ℤ) < 2 ^ k := by positivity
  have : (4 : ℤ) ^ k < 2 * ((univ.filter (fun z : Fin k → Bool × Bool =>
      (univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card % 2 = 0)).card : ℤ) := by
    linarith
  exact_mod_cast this

end PEqualNP.Outside.L_lib_7322_aux

open PEqualNP.Outside.L_lib_7322_aux in
theorem PEqualNP.Outside.L_lib_7322 : ∀ (k : ℕ),
  let ipSet : Finset (Fin k → Bool × Bool) :=
    Finset.univ.filter (fun z => (Finset.univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card % 2 = 0)
  let nodeSol (E : List ((Fin k → ZMod 4 × ZMod 4) × ZMod 4)) : Finset (Fin k → Bool × Bool) :=
    Finset.univ.filter (fun z =>
      ∀ r ∈ E, Finset.univ.sum (fun m : Fin k =>
        (if (z m).1 = true then (r.1 m).1 else (0 : ZMod 4)) +
        (if (z m).2 = true then (r.1 m).2 else (0 : ZMod 4))) + r.2 = 0)
  (∀ E : List ((Fin k → ZMod 4 × ZMod 4) × ZMod 4),
    nodeSol E ⊆ ipSet → (nodeSol E).card ^ 2 ≤ 8 ^ k) ∧
  (∀ F : List (List ((Fin k → ZMod 4 × ZMod 4) × ZMod 4)),
    (∀ E ∈ F, nodeSol E ⊆ ipSet) →
    (∀ z ∈ ipSet, ∃ E ∈ F, z ∈ nodeSol E) →
    2 ^ k < 4 * F.length ^ 2) := by
  intro k ipSet nodeSol
  have P1 : ∀ E : List ((Fin k → ZMod 4 × ZMod 4) × ZMod 4),
      nodeSol E ⊆ ipSet → (nodeSol E).card ^ 2 ≤ 8 ^ k := by
    intro E hE
    apply mainS
    · intro s hs t ht u hu hsu htu
      simp only [nodeSol, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht hu ⊢
      intro r hr
      have e1 := hs r hr
      have e2 := ht r hr
      have e3 := hu r hr
      simp only [Finset.sum_add_distrib] at e1 e2 e3 ⊢
      have q1 : (∑ m : Fin k, (if (s m).2 = true then (r.1 m).2 else (0 : ZMod 4)))
          = ∑ m : Fin k, (if (u m).2 = true then (r.1 m).2 else (0 : ZMod 4)) := by
        refine Finset.sum_congr rfl (fun m _ => ?_); rw [hsu m]
      have q2 : (∑ m : Fin k, (if (t m).1 = true then (r.1 m).1 else (0 : ZMod 4)))
          = ∑ m : Fin k, (if (u m).1 = true then (r.1 m).1 else (0 : ZMod 4)) := by
        refine Finset.sum_congr rfl (fun m _ => ?_); rw [htu m]
      linear_combination e1 + e2 - e3 - q1 - q2
    · intro z hz
      have := hE hz
      simp only [ipSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
  refine ⟨P1, ?_⟩
  intro F hF hcov
  have hcard := ip_card k
  have cover : ipSet.card ≤ (F.map (fun E => (nodeSol E).card)).sum := by
    have : ipSet ⊆ (F.map nodeSol).foldr (· ∪ ·) ∅ := by
      intro z hz
      obtain ⟨E, hEF, hzE⟩ := hcov z hz
      clear hcov hF P1 hcard
      induction F with
      | nil => simp at hEF
      | cons E' F ih =>
        simp only [List.map_cons, List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.1 hEF with h | h
        · subst h; exact Or.inl hzE
        · exact Or.inr (ih h)
    refine (Finset.card_le_card this).trans ?_
    clear this hcov hF P1 hcard
    induction F with
    | nil => simp
    | cons E F ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)
  have hsq : ((F.map (fun E => (nodeSol E).card)).sum) ^ 2 ≤ F.length ^ 2 * 8 ^ k := by
    have hb : ∀ E ∈ F, (nodeSol E).card ^ 2 ≤ 8 ^ k := fun E hE => P1 E (hF E hE)
    clear hcov hF P1 hcard cover
    induction F with
    | nil => simp
    | cons E F ih =>
      have h1 := hb E List.mem_cons_self
      have h2 := ih (fun E' hE' => hb E' (List.mem_cons_of_mem _ hE'))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      set x := (nodeSol E).card
      set y := (F.map (fun E => (nodeSol E).card)).sum
      set L := F.length
      set B := 8 ^ k
      have hxy : x * y ≤ L * B := by
        have : (x * y) ^ 2 ≤ (L * B) ^ 2 := by
          rw [mul_pow, mul_pow]
          calc x ^ 2 * y ^ 2 ≤ B * (L ^ 2 * B) := Nat.mul_le_mul h1 h2
            _ = L ^ 2 * B ^ 2 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      nlinarith
  have h16 : (4 ^ k) ^ 2 < 4 * (ipSet.card) ^ 2 := by
    have := Nat.pow_lt_pow_left hcard (by norm_num : (2 : ℕ) ≠ 0)
    rw [mul_pow] at this
    simpa [ipSet] using this
  have hc2 : ipSet.card ^ 2 ≤ F.length ^ 2 * 8 ^ k :=
    (Nat.pow_le_pow_left cover 2).trans hsq
  have e : (4 ^ k) ^ 2 = 2 ^ k * 8 ^ k := by
    rw [← mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have : 2 ^ k * 8 ^ k < 4 * F.length ^ 2 * 8 ^ k := by
    calc 2 ^ k * 8 ^ k = (4 ^ k) ^ 2 := e.symm
      _ < 4 * ipSet.card ^ 2 := h16
      _ ≤ 4 * (F.length ^ 2 * 8 ^ k) := Nat.mul_le_mul_left 4 hc2
      _ = 4 * F.length ^ 2 * 8 ^ k := by ring
  exact Nat.lt_of_mul_lt_mul_right this
