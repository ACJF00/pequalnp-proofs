import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_5220 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 7, 9, 11, 13, 15, 18, 33, 37, 41, 45, 48, 50, 52, 54, 73, 75, 77, 79, 82, 86, 90, 94, 109, 112, 114, 116, 118, 120, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  have key := congrArg (fun s => (fun i : Fin 7 => decide (i = 0)) ∈ s) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at key
  refine absurd (key.mpr ?_) (by decide)
  refine ⟨fun p => (if (fun _ : Fin 7 => false) = p then 1 else 0)
    + (if (fun i : Fin 7 => decide (i = 1)) = p then 1 else 0)
    + (if (fun i : Fin 7 => decide (i.val < 2)) = p then 1 else 0), ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ,
      true_and]
    decide
  · intro i
    simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_filter, Finset.mem_univ, true_and]
    revert i
    decide
