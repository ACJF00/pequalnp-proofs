import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5092_aux

theorem key (R : Finset (Fin 7 → Bool)) (x a b d : Fin 7 → Bool)
    (hx : x ∉ R) (ha : a ∈ R) (hb : b ∈ R) (hd : d ∈ R)
    (hc : ∀ i, ((if a i then 1 else 0 : ZMod 4) + 3 * (if b i then 1 else 0)
      + (if d i then 1 else 0)) = (if x i then 1 else 0)) :
    R ≠ @Finset.filter (Fin 7 → Bool)
      (fun x => ∃ c : (Fin 7 → Bool) → ZMod 4,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * (if p i then 1 else 0 : ZMod 4))
          = (if x i then 1 else 0 : ZMod 4))
      (fun x => Classical.propDecidable _) Finset.univ := by
  intro h
  apply hx
  rw [h]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun p => (if p = a then 1 else 0) + (if p = b then 3 else 0)
    + (if p = d then 1 else 0), ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', ha, hb, hd, if_true]
    decide
  · intro i
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ha, hb, hd, if_true, one_mul]
    exact hc i

end PEqualNP.Outside.L_lib_5092_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_5092 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 18, 20, 22, 25, 27, 29, 34, 36, 38, 41, 43, 45, 49, 50, 51, 52, 54, 57, 59, 60, 61, 62, 65, 66, 67, 68, 70, 73, 75, 76, 77, 78, 82, 84, 86, 89, 91, 93, 98, 100, 102, 105, 107, 109, 113, 114, 115, 116, 118, 121, 123, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  refine PEqualNP.Outside.L_lib_5092_aux.key _
    ![true, false, true, false, false, false, false]
    ![true, false, false, false, false, false, false]
    ![false, true, false, false, false, false, false]
    ![false, true, true, false, false, false, false] ?_ ?_ ?_ ?_ ?_ h
  all_goals (try simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true])
  all_goals decide
