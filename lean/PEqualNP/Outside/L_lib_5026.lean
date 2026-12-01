import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5026_aux

def pt (n : Nat) : Fin 7 → Bool := fun i => Nat.testBit n i

def T : Finset (Fin 7 → Bool) := {pt 1, pt 2, pt 22}

def cf (p : Fin 7 → Bool) : ZMod 4 :=
  if p = pt 1 then 1 else if p = pt 2 then 3 else if p = pt 22 then 1 else 0

theorem cf_zero (p : Fin 7 → Bool) (hp : p ∉ T) : cf p = 0 := by
  unfold T at hp
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  simp [cf, h1, h2, h3]

theorem aux (R : Finset (Fin 7 → Bool)) (hR : T ⊆ R) :
    ∃ c : (Fin 7 → Bool) → ZMod 4, (∑ p ∈ R, c p) = 1 ∧
      ∀ i, (∑ p ∈ R, c p * (if p i = true then (1 : ZMod 4) else 0))
        = (if pt 21 i = true then (1 : ZMod 4) else 0) := by
  refine ⟨cf, ?_, ?_⟩
  · rw [← Finset.sum_subset hR (fun p _ hp => cf_zero p hp)]
    decide
  · intro i
    rw [← Finset.sum_subset hR (fun p _ hp => by simp [cf_zero p hp])]
    revert i
    decide

end PEqualNP.Outside.L_lib_5026_aux

open PEqualNP.Outside.L_lib_5026_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_5026 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 22, 23, 29, 30, 31, 33, 34, 41, 43, 45, 46, 47, 49, 50, 61, 62, 65, 66, 77, 78, 80, 81, 82, 84, 86, 93, 94, 96, 97, 98, 104, 105, 109, 110, 112, 113, 114, 116, 117, 118, 120, 121, 122, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  dsimp only at h
  have h2 := Finset.ext_iff.mp h (pt 21)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
  refine absurd (h2.mpr (aux _ ?_)) ?_
  · intro p hp
    unfold T at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> decide
  · decide
