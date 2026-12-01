import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5130_aux

def pt (n : Nat) : Fin 7 → Bool := fun i => n.testBit i

def cw : (Fin 7 → Bool) → ZMod 2 := fun p =>
  if p = pt 64 ∨ p = pt 4 ∨ p = pt 8 then 1 else 0

def relS : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))

set_option maxRecDepth 100000 in
theorem not_mem : pt 76 ∉ relS := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hsum : (∑ p ∈ relS, cw p) = 1 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hcoord : ∀ i, (∑ p ∈ relS, cw p * (fun k (v : Bool) => (if v then 1 else 0 : ZMod k)) 2 (p i))
    = (fun k (v : Bool) => (if v then 1 else 0 : ZMod k)) 2 (pt 76 i) := by decide

set_option maxRecDepth 100000 in
theorem gen (R : Finset (Fin 7 → Bool)) (x : Fin 7 → Bool) (c : (Fin 7 → Bool) → ZMod 2)
    (hx : x ∉ R) (hs : (∑ p ∈ R, c p) = 1)
    (hc : ∀ i, (∑ p ∈ R, c p * (fun k (v : Bool) => (if v then 1 else 0 : ZMod k)) 2 (p i))
      = (fun k (v : Bool) => (if v then 1 else 0 : ZMod k)) 2 (x i)) :
    R ≠ @Finset.filter (Fin 7 → Bool)
      (fun x => ∃ c : (Fin 7 → Bool) → ZMod 2, (∑ p ∈ R, c p) = 1 ∧
        ∀ i, (∑ p ∈ R, c p * (fun k (v : Bool) => (if v then 1 else 0 : ZMod k)) 2 (p i))
          = (fun k (v : Bool) => (if v then 1 else 0 : ZMod k)) 2 (x i))
      (fun x => Classical.propDecidable _) Finset.univ := by
  intro h
  exact hx ((Finset.ext_iff.mp h x).mpr ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, c, hs, hc⟩))

end PEqualNP.Outside.L_lib_5130_aux

open PEqualNP.Outside.L_lib_5130_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_5130 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel) := by
  exact gen relS (pt 76) cw not_mem hsum hcoord
