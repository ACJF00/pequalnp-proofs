import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4680_aux

def T : Finset (Fin 6 → Bool) :=
  {fun _ => false, fun i => decide (i.val = 0), fun i => decide (i.val = 2 ∨ i.val = 3)}

def X : Fin 6 → Bool := fun i => decide (i.val = 0 ∨ i.val = 2 ∨ i.val = 3)

def c : (Fin 6 → Bool) → ZMod 2 := fun p => if p ∈ T then 1 else 0

theorem sumT : (∑ p ∈ T, c p) = 1 := by decide

theorem sumTi : ∀ i, (∑ p ∈ T, c p * (if p i then (1 : ZMod 2) else 0))
    = (if X i then (1 : ZMod 2) else 0) := by decide

theorem hullmem (R : Finset (Fin 6 → Bool)) (hT : T ⊆ R) :
    ∃ c : (Fin 6 → Bool) → ZMod 2, (∑ p ∈ R, c p) = 1 ∧
      ∀ i, (∑ p ∈ R, c p * (if p i then (1 : ZMod 2) else 0)) = (if X i then (1 : ZMod 2) else 0) := by
  refine ⟨c, ?_, fun i => ?_⟩
  · rw [← Finset.sum_subset hT (fun x _ hx => by simp [c, hx])]
    exact sumT
  · rw [← Finset.sum_subset hT (fun x _ hx => by simp [c, hx])]
    exact sumTi i

end PEqualNP.Outside.L_lib_4680_aux

open PEqualNP.Outside.L_lib_4680_aux in
theorem PEqualNP.Outside.L_lib_4680 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 12, 22, 26, 37, 41, 51, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  dsimp only at h
  have hX := congrArg (fun s => X ∈ s) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
  have hT : T ⊆ Finset.univ.filter (fun p : Fin 6 → Bool => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 12, 22, 26, 37, 41, 51, 60, 61, 62, 63} : Finset Nat) ↔ True)) := by
    intro p hp
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter]
    rcases hp with rfl | rfl | rfl <;> exact ⟨Finset.mem_univ _, by decide⟩
  have hnot : ¬ ((∑ i : Fin 6, if X i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 12, 22, 26, 37, 41, 51, 60, 61, 62, 63} : Finset Nat) ↔ True) := by
    decide
  exact hnot (hX.mpr (hullmem _ hT))
