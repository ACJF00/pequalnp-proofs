import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_5254 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  dsimp only at h
  rw [Finset.ext_iff] at h
  have h1 := (h (fun i => decide (i = 0))).mpr (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun p =>
      if p = (fun i => decide (i = 0 ∨ i = 4)) then 1
      else if p = (fun i => decide (i = 4)) then -1
      else if p = (fun _ => false) then 1 else 0, ?_, ?_⟩
    · decide
    · decide)
  revert h1
  decide
