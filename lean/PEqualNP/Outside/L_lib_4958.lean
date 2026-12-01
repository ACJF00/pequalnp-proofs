import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4958_aux

def bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0

def InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 10, 12, 14, 16, 17, 20, 24, 25, 34, 38, 46, 48, 49, 52, 60, 67, 75, 78, 79, 81, 89, 93, 102, 103, 107, 110, 111, 113, 115, 117, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))

def pat (n : Nat) : Fin 7 → Bool := fun i => Nat.testBit n i

def coef : (Fin 7 → Bool) → ZMod 3 := fun p =>
  if p = pat 0 then 1 else if p = pat 1 then 2 else if p = pat 67 then 1 else 0

theorem x_notin : pat 66 ∉ rel := by decide

theorem sum1 : (∑ p ∈ rel, coef p) = 1 := by decide

theorem sum2 : ∀ i, (∑ p ∈ rel, coef p * bit 3 (p i)) = bit 3 (pat 66 i) := by decide

theorem x_in : pat 66 ∈ hull 3 rel := by
  unfold hull
  exact (@Finset.mem_filter _ (fun x => InHull 3 rel x)
    (fun x => Classical.propDecidable (InHull 3 rel x)) _ _).mpr ⟨Finset.mem_univ _, coef, sum1, sum2⟩

theorem main : rel ≠ hull 3 rel := by
  intro h
  exact x_notin (h ▸ x_in)

end PEqualNP.Outside.L_lib_4958_aux

theorem PEqualNP.Outside.L_lib_4958 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 10, 12, 14, 16, 17, 20, 24, 25, 34, 38, 46, 48, 49, 52, 60, 67, 75, 78, 79, 81, 89, 93, 102, 103, 107, 110, 111, 113, 115, 117, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel) := by
  intro h
  exact PEqualNP.Outside.L_lib_4958_aux.main h
