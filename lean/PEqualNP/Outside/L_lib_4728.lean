import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4728_aux

def p0 : Fin 6 → Bool := fun _ => false
def p1 : Fin 6 → Bool := fun i => decide ((i : Nat) = 0)
def p2 : Fin 6 → Bool := fun i => decide ((i : Nat) = 1)
def x0 : Fin 6 → Bool := fun i => decide ((i : Nat) < 2)

theorem key (R : Finset (Fin 6 → Bool)) (h0 : p0 ∈ R) (h1 : p1 ∈ R) (h2 : p2 ∈ R) :
    ∃ c : (Fin 6 → Bool) → ZMod 2, (∑ p ∈ R, c p) = 1 ∧
      ∀ i, (∑ p ∈ R, c p * (if p i = true then 1 else 0)) = (if x0 i = true then 1 else 0) := by
  have hs : R ∩ ({p0, p1, p2} : Finset (Fin 6 → Bool)) = {p0, p1, p2} :=
    Finset.inter_eq_right.mpr (by simp [Finset.insert_subset_iff, h0, h1, h2])
  refine ⟨fun p => if p ∈ ({p0, p1, p2} : Finset (Fin 6 → Bool)) then 1 else 0, ?_, ?_⟩
  · rw [Finset.sum_ite_mem, hs]
    decide
  · intro i
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, hs]
    revert i
    decide

end PEqualNP.Outside.L_lib_4728_aux

open PEqualNP.Outside.L_lib_4728_aux in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_4728 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 7, 8, 9, 12, 24, 25, 28, 35, 38, 39, 51, 54, 55, 56, 57, 59, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  dsimp only at h
  refine absurd ((Finset.ext_iff.mp h x0).mpr
    ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
      ⟨Finset.mem_univ _, key _ ?_ ?_ ?_⟩)) ?_
  all_goals rw [Finset.mem_filter]
  all_goals first
    | decide
    | exact ⟨Finset.mem_univ _, by decide⟩
