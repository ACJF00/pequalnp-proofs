import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_18961_aux

def F (t : ℕ) (s : ZMod 3) : ℕ :=
  ((Finset.univ : Finset (Fin t → ZMod 3)).filter
    (fun p => (∀ i, p i ≠ 0) ∧ (Finset.univ : Finset (Fin t)).sum p = s)).card

theorem key (A : Prop) [Decidable A] (a x s : ZMod 3) (ha : a ≠ 0) :
    (if (a ≠ 0 ∧ A) ∧ a + x = s then 1 else 0 : ℕ) = if A ∧ x = s - a then 1 else 0 := by
  have e : (a + x = s) ↔ (x = s - a) := ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
  simp only [e, ne_eq, ha, not_false_eq_true, true_and]

theorem F_succ (t : ℕ) (s : ZMod 3) : F (t+1) s = F t (s-1) + F t (s-2) := by
  unfold F
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => ZMod 3)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [Finset.sum_congr rfl (fun q _ => key _ (1 : ZMod 3) _ s (by decide)),
    Finset.sum_congr rfl (fun q _ => key _ (2 : ZMod 3) _ s (by decide))]
  simp

theorem F_zero : F 0 0 = 1 ∧ F 0 1 = 0 ∧ F 0 2 = 0 := by decide

theorem F_closed (t : ℕ) : 3 * (F t 0 : ℤ) = 2^t + 2*(-1)^t ∧ 3 * (F t 1 : ℤ) = 2^t - (-1)^t ∧
    3 * (F t 2 : ℤ) = 2^t - (-1)^t := by
  induction t with
  | zero =>
    obtain ⟨h0, h1, h2⟩ := F_zero
    simp [h0, h1, h2]
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    rw [F_succ, F_succ, F_succ]
    rw [show (0:ZMod 3) - 1 = 2 from by decide, show (0:ZMod 3) - 2 = 1 from by decide,
      show (1:ZMod 3) - 1 = 0 from by decide, show (1:ZMod 3) - 2 = 2 from by decide,
      show (2:ZMod 3) - 1 = 1 from by decide, show (2:ZMod 3) - 2 = 0 from by decide]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ, pow_succ]; linear_combination h2 + h1
    · rw [pow_succ, pow_succ]; linear_combination h0 + h2
    · rw [pow_succ, pow_succ]; linear_combination h1 + h0

theorem point (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] (x y z : ZMod 3) :
    (if A ∧ B ∧ C ∧ x + z = 0 ∧ y + z = 0 then 1 else 0 : ℕ) =
      (if C ∧ z = 0 then 1 else 0) * (if A ∧ x = 0 then 1 else 0) * (if B ∧ y = 0 then 1 else 0) +
      (if C ∧ z = 1 then 1 else 0) * (if A ∧ x = 2 then 1 else 0) * (if B ∧ y = 2 then 1 else 0) +
      (if C ∧ z = 2 then 1 else 0) * (if A ∧ x = 1 then 1 else 0) * (if B ∧ y = 1 then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp only [hA, hB, hC, true_and,
    false_and, ite_false, mul_zero, zero_mul, add_zero] <;> revert x y z <;> decide

theorem main_card (t1 t2 t : ℕ) :
    ((Finset.univ : Finset ((Fin t1 → ZMod 3) × (Fin t2 → ZMod 3) × (Fin t → ZMod 3))).filter
      (fun p =>
        (∀ i : Fin t1, p.1 i ≠ 0) ∧
        (∀ j : Fin t2, p.2.1 j ≠ 0) ∧
        (∀ l : Fin t, p.2.2 l ≠ 0) ∧
        (Finset.univ : Finset (Fin t1)).sum p.1 + (Finset.univ : Finset (Fin t)).sum p.2.2 = 0 ∧
        (Finset.univ : Finset (Fin t2)).sum p.2.1 + (Finset.univ : Finset (Fin t)).sum p.2.2 = 0)).card
      = F t 0 * F t1 0 * F t2 0 + F t 1 * F t1 2 * F t2 2 + F t 2 * F t1 1 * F t2 1 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  simp only [point, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [F, Finset.card_filter]

end PEqualNP.Outside.L_lib_18961_aux

open PEqualNP.Outside.L_lib_18961_aux in
theorem PEqualNP.Outside.L_lib_18961 : ∀ (t1 t2 t : ℕ),
  9 *
    (((Finset.univ : Finset ((Fin t1 → ZMod 3) × (Fin t2 → ZMod 3) × (Fin t → ZMod 3))).filter
      (fun p =>
        (∀ i : Fin t1, p.1 i ≠ 0) ∧
        (∀ j : Fin t2, p.2.1 j ≠ 0) ∧
        (∀ l : Fin t, p.2.2 l ≠ 0) ∧
        (Finset.univ : Finset (Fin t1)).sum p.1 + (Finset.univ : Finset (Fin t)).sum p.2.2 = 0 ∧
        (Finset.univ : Finset (Fin t2)).sum p.2.1 + (Finset.univ : Finset (Fin t)).sum p.2.2 = 0)).card : ℤ) =
  (2 : ℤ) ^ (t1 + t2 + t) +
    2 * (2 : ℤ) ^ t2 * (-1 : ℤ) ^ (t1 + t) +
    2 * (2 : ℤ) ^ t1 * (-1 : ℤ) ^ (t2 + t) +
    2 * (2 : ℤ) ^ t * (-1 : ℤ) ^ (t1 + t2) +
    2 * (-1 : ℤ) ^ (t1 + t2 + t) := by
  intro t1 t2 t
  rw [main_card]
  push_cast
  obtain ⟨a0, a1, a2⟩ := F_closed t
  obtain ⟨b0, b1, b2⟩ := F_closed t1
  obtain ⟨c0, c1, c2⟩ := F_closed t2
  have h : (3 : ℤ) * (9 * ((F t 0 : ℤ) * F t1 0 * F t2 0 + F t 1 * F t1 2 * F t2 2 +
      F t 2 * F t1 1 * F t2 1)) =
      3 * ((2 : ℤ) ^ (t1 + t2 + t) +
    2 * (2 : ℤ) ^ t2 * (-1 : ℤ) ^ (t1 + t) +
    2 * (2 : ℤ) ^ t1 * (-1 : ℤ) ^ (t2 + t) +
    2 * (2 : ℤ) ^ t * (-1 : ℤ) ^ (t1 + t2) +
    2 * (-1 : ℤ) ^ (t1 + t2 + t)) := by
    linear_combination (9 * (F t1 0 : ℤ) * F t2 0) * a0 + (3 * (2^t + 2*(-1:ℤ)^t) * F t2 0) * b0
      + ((2^t + 2*(-1:ℤ)^t) * (2^t1 + 2*(-1:ℤ)^t1)) * c0
      + (9 * (F t1 2 : ℤ) * F t2 2) * a1 + (3 * (2^t - (-1:ℤ)^t) * F t2 2) * b2
      + ((2^t - (-1:ℤ)^t) * (2^t1 - (-1:ℤ)^t1)) * c2
      + (9 * (F t1 1 : ℤ) * F t2 1) * a2 + (3 * (2^t - (-1:ℤ)^t) * F t2 1) * b1
      + ((2^t - (-1:ℤ)^t) * (2^t1 - (-1:ℤ)^t1)) * c1
  linarith
