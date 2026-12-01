import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5178_aux

def xa : Fin 7 → Bool := fun _ => false
def xb : Fin 7 → Bool := fun i => decide (i = 3 ∨ i = 4)
def xc : Fin 7 → Bool := fun i => decide (i = 0 ∨ i = 3 ∨ i = 4)
def x1 : Fin 7 → Bool := fun i => decide (i = 0)

theorem key (R : Finset (Fin 7 → Bool)) (ha : xa ∈ R) (hb : xb ∈ R) (hc : xc ∈ R) :
    ∃ c : (Fin 7 → Bool) → ZMod 2,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * (if p i then 1 else 0 : ZMod 2))
        = (if x1 i then 1 else 0 : ZMod 2) := by
  have hsub : ({xa, xb, xc} : Finset (Fin 7 → Bool)) ⊆ R := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hT : R.filter (fun p => p ∈ ({xa, xb, xc} : Finset (Fin 7 → Bool))) = {xa, xb, xc} := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  refine ⟨fun p => if p ∈ ({xa, xb, xc} : Finset (Fin 7 → Bool)) then 1 else 0, ?_, ?_⟩
  · rw [← Finset.sum_filter, hT]; decide
  · intro i
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, hT]
    revert i; decide

end PEqualNP.Outside.L_lib_5178_aux

open PEqualNP.Outside.L_lib_5178_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_5178 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 40, 42, 44, 46, 48, 50, 52, 54, 73, 75, 77, 79, 81, 83, 85, 87, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  have hmem : ∀ R : Finset (Fin 7 → Bool), xa ∈ R → xb ∈ R → xc ∈ R →
      R = @Finset.filter (Fin 7 → Bool)
        (fun x => ∃ c : (Fin 7 → Bool) → ZMod 2, (∑ p ∈ R, c p) = 1 ∧
          ∀ i, (∑ p ∈ R, c p * (if p i then 1 else 0 : ZMod 2)) = (if x i then 1 else 0 : ZMod 2))
        (fun x => Classical.propDecidable _) Finset.univ → x1 ∈ R := by
    intro R ha hb hc hR
    rw [hR]
    exact (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr
      ⟨Finset.mem_univ _, key R ha hb hc⟩
  have hx := hmem _
    (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; decide)
    (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; decide)
    (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; decide) h
  revert hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  decide
