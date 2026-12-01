import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_5218 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 58, 60, 67, 69, 74, 76, 83, 85, 90, 92, 99, 101, 106, 108, 115, 117, 122, 124} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  simp only [] at h
  have hx := Finset.ext_iff.mp h ![true, true, false, false, false, false, false]
  rw [Finset.mem_filter, Finset.mem_filter] at hx
  have hl : ¬ (![true, true, false, false, false, false, false] ∈ (Finset.univ : Finset (Fin 7 → Bool)) ∧
      ((∑ i : Fin 7, if (![true, true, false, false, false, false, false] : Fin 7 → Bool) i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 58, 60, 67, 69, 74, 76, 83, 85, 90, 92, 99, 101, 106, 108, 115, 117, 122, 124} : Finset Nat) ↔ (0 : Nat) = 1)) := by
    decide +kernel
  apply hl
  rw [hx]
  refine ⟨Finset.mem_univ _, fun p => if p = ![true, true, true, false, false, false, false] then 1
    else if p = ![true, true, false, true, false, false, false] then 1
    else if p = ![true, true, true, true, false, false, false] then 3 else 0, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
