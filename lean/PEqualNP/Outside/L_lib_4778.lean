import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

open Finset

theorem PEqualNP.Outside.L_lib_4778 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 12, 13, 14, 15, 17, 19, 28, 30, 33, 35, 44, 46, 48, 49, 50, 51, 60, 62} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 3 rel) := by
  intro h
  dsimp only at h
  have hx := congrArg (fun s => (fun i : Fin 6 => decide (i = 0)) ∈ s) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hc : ∃ c : (Fin 6 → Bool) → ZMod 3,
      (∑ p ∈ Finset.univ.filter (fun p : Fin 6 → Bool => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 12, 13, 14, 15, 17, 19, 28, 30, 33, 35, 44, 46, 48, 49, 50, 51, 60, 62} : Finset Nat) ↔ (0 : Nat) = 1)), c p) = 1 ∧
      ∀ i, (∑ p ∈ Finset.univ.filter (fun p : Fin 6 → Bool => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 12, 13, 14, 15, 17, 19, 28, 30, 33, 35, 44, 46, 48, 49, 50, 51, 60, 62} : Finset Nat) ↔ (0 : Nat) = 1)), c p * (if p i then (1 : ZMod 3) else 0))
        = (if decide (i = 0) then (1 : ZMod 3) else 0) := by
    refine ⟨fun p => if p = (fun _ => false) then 1 else if p = (fun i => decide (i = 2)) then 2
      else if p = (fun i => decide (i = 0 ∨ i = 2)) then 1 else 0, ?_, ?_⟩
    · decide
    · decide
  have := hx.mpr hc
  revert this
  decide
