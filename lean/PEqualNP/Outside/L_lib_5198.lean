import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5198_aux

def p0 : Fin 7 → Bool := fun _ => false
def p2 : Fin 7 → Bool := fun i => decide (i.val = 1)
def p3 : Fin 7 → Bool := fun i => decide (i.val < 2)
def x1 : Fin 7 → Bool := fun i => decide (i.val = 0)

def cf : (Fin 7 → Bool) → ZMod 3 := fun p =>
  if p = p3 then 1 else if p = p0 then 1 else if p = p2 then 2 else 0

end PEqualNP.Outside.L_lib_5198_aux

open PEqualNP.Outside.L_lib_5198_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_5198 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 15, 17, 21, 25, 29, 33, 37, 39, 42, 48, 49, 53, 55, 58, 61, 66, 69, 72, 74, 78, 79, 85, 88, 90, 94, 98, 102, 106, 110, 112, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 3 rel) := by
  intro h
  dsimp only at h
  set rel : Finset (Fin 7 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 15, 17, 21, 25, 29, 33, 37, 39, 42, 48, 49, 53, 55, 58, 61, 66, 69, 72, 74, 78, 79, 85, 88, 90, 94, 98, 102, 106, 110, 112, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1)) with hrel
  have hs : (∑ p ∈ rel, cf p) = 1 := by rw [hrel]; decide
  have hc : ∀ i : Fin 7, (∑ p ∈ rel, cf p * (if p i then (1 : ZMod 3) else 0)) =
      (if x1 i then 1 else 0) := by rw [hrel]; decide
  have hx : x1 ∈ rel := by
    rw [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨cf, hs, hc⟩
  revert hx
  rw [hrel]
  decide
