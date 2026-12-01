import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4686_aux

def S : Finset (Fin 6 → Bool) :=
  {fun i => decide (i.val = 0), fun i => decide (i.val = 1), fun i => decide (i.val = 2)}

def X : Fin 6 → Bool := fun i => decide (i.val < 3)

theorem mem_filter' {α : Type} (p : α → Prop) (d : DecidablePred p) (s : Finset α) (a : α) :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

set_option maxRecDepth 10000 in
theorem aux (R : Finset (Fin 6 → Bool)) (hS : S ⊆ R) (hx : X ∉ R) :
    R ≠ @Finset.filter (Fin 6 → Bool) (fun x => ∃ c : (Fin 6 → Bool) → ZMod 2,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * (if p i = true then 1 else 0))
        = (if x i = true then 1 else 0))
      (fun x => Classical.propDecidable _) Finset.univ := by
  intro h
  apply hx
  refine (Finset.ext_iff.mp h X).mpr ?_
  refine (mem_filter' _ _ _ _).mpr ⟨Finset.mem_univ _,
    fun p => if p ∈ S then 1 else 0, ?_, ?_⟩
  · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
    decide
  · intro i
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
    revert i
    decide

end PEqualNP.Outside.L_lib_4686_aux

open PEqualNP.Outside.L_lib_4686_aux in
theorem PEqualNP.Outside.L_lib_4686 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 12, 20, 28, 35, 43, 51, 59, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  dsimp only at h
  refine aux _ ?_ ?_ h
  · intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;>
      exact (@Finset.mem_filter _ _ _ _ _).mpr ⟨Finset.mem_univ _, by decide⟩
  · intro hm
    exact absurd ((@Finset.mem_filter _ _ _ _ _).mp hm).2 (by decide)
