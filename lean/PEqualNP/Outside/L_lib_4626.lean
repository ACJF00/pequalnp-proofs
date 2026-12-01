import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_4626 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 6, 9, 14, 17, 22, 25, 30} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  simp only at h
  have key := congrArg (fun s => (fun i : Fin 5 => decide (i = 0)) ∈ s) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at key
  have h1 : ¬ ((∑ i : Fin 5, if (fun i : Fin 5 => decide (i = 0)) i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 6, 9, 14, 17, 22, 25, 30} : Finset Nat) ↔ (0 : Nat) = 1) := by
    decide
  apply h1
  rw [key]
  refine ⟨fun p => if p = (fun _ => false) ∨ p = (fun i : Fin 5 => decide (i = 1)) ∨ p = (fun i : Fin 5 => decide (i.val < 2)) then 1 else 0, ?_, ?_⟩
  · decide
  · decide
