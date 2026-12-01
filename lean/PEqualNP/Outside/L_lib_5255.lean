import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_5255 : let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel := by
  intro bit InHull hull rel
  have hrel : rel = Finset.univ := by
    ext p
    simp [rel]
  have hx : ∀ x, InHull 2 Finset.univ x := by
    intro x
    refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
    · simp
    · intro i
      simp [ite_mul]
  rw [hrel]
  ext x
  simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun _ => hx x, fun _ => trivial⟩
