import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5182_aux

def bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0

def InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 40, 42, 44, 46, 48, 50, 52, 54, 73, 75, 77, 79, 81, 83, 85, 87, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))

def A : Fin 7 → Bool := ![false, false, false, false, false, false, false]
def B : Fin 7 → Bool := ![true, false, false, true, true, false, false]
def D : Fin 7 → Bool := ![false, false, false, true, false, false, false]
def X : Fin 7 → Bool := ![true, false, false, false, true, false, false]

theorem hA : A ∈ rel := by
  unfold rel; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by decide⟩
theorem hB : B ∈ rel := by
  unfold rel; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by decide⟩
theorem hD : D ∈ rel := by
  unfold rel; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by decide⟩
theorem hX : X ∉ rel := by
  unfold rel; rw [Finset.mem_filter]; intro h; exact absurd h.2 (by decide)

theorem main : ¬ rel = hull 4 rel := by
  intro h
  have hx : X ∈ hull 4 rel := by
    unfold hull
    rw [@Finset.mem_filter _ _ (fun x => Classical.propDecidable (InHull 4 rel x))]
    refine ⟨Finset.mem_univ _, fun p => (if p = A then 1 else 0) + (if p = B then 1 else 0)
      + (if p = D then 3 else 0), ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hA, hB, hD, ite_true]
      decide
    · intro i
      simp only [add_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', hA, hB, hD, ite_true]
      revert i
      decide
  rw [← h] at hx
  exact hX hx

end PEqualNP.Outside.L_lib_5182_aux

theorem PEqualNP.Outside.L_lib_5182 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 40, 42, 44, 46, 48, 50, 52, 54, 73, 75, 77, 79, 81, 83, 85, 87, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel) :=
  PEqualNP.Outside.L_lib_5182_aux.main
