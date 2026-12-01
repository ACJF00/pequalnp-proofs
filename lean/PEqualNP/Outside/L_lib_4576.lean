import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_4576 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 10, 21, 25, 26, 27, 29, 30, 31} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  dsimp only at h
  have h2 := congrArg (fun s => (fun i : Fin 5 => decide ((i : Nat) < 2)) ∈ s) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at h2
  apply absurd (h2.mpr ⟨fun p => if p = (fun i : Fin 5 => decide ((i : Nat) = 0)) then 1
      else if p = (fun i : Fin 5 => decide ((i : Nat) = 1)) then 1
      else if p = (fun _ => false) then 3 else 0, ?_, ?_⟩)
  · decide
  · decide
  · decide
