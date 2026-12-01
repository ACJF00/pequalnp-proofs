import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5188_aux

def P0 : Fin 7 → Bool := fun _ => false
def P2 : Fin 7 → Bool := fun i => decide (i = 1)
def P3 : Fin 7 → Bool := fun i => decide (i.val < 2)
def X : Fin 7 → Bool := fun i => decide (i = 0)

def cf : (Fin 7 → Bool) → ZMod 4 := fun p =>
  if p = P0 then 1 else if p = P3 then 1 else if p = P2 then -1 else 0

end PEqualNP.Outside.L_lib_5188_aux

open PEqualNP.Outside.L_lib_5188_aux in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_5188 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 17, 21, 25, 27, 29, 31, 34, 42, 46, 50, 58, 62, 65, 69, 77, 81, 85, 93, 96, 98, 100, 102, 106, 110, 112, 114, 116, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  dsimp only at h
  have hx : X ∈ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 17, 21, 25, 27, 29, 31, 34, 42, 46, 50, 58, 62, 65, 69, 77, 81, 85, 93, 96, 98, 100, 102, 106, 110, 112, 114, 116, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1)) := by
    rw [h]
    refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).2
      ⟨Finset.mem_univ _, cf, ?_, ?_⟩
    · decide
    · decide
  revert hx
  decide
