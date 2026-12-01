import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5192_aux

def p0 : Fin 7 → Bool := fun _ => false
def p5 : Fin 7 → Bool := fun i => decide (i = 0 ∨ i = 2)
def p4 : Fin 7 → Bool := fun i => decide (i = 2)
def px : Fin 7 → Bool := fun i => decide (i = 0)

def cf : (Fin 7 → Bool) → ZMod 3 := fun p =>
  if p = p0 then 1 else if p = p5 then 1 else if p = p4 then 2 else 0

theorem sum_eq (R : Finset (Fin 7 → Bool)) (h0 : p0 ∈ R) (h5 : p5 ∈ R) (h4 : p4 ∈ R)
    (g : (Fin 7 → Bool) → ZMod 3) (hg : ∀ p, p ≠ p0 → p ≠ p5 → p ≠ p4 → g p = 0) :
    (∑ p ∈ R, g p) = g p0 + g p5 + g p4 := by
  have hT : ({p0, p5, p4} : Finset (Fin 7 → Bool)) ⊆ R := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  rw [← Finset.sum_subset hT (fun p _ hp => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    exact hg p hp.1 hp.2.1 hp.2.2)]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

theorem cf_zero : ∀ p, p ≠ p0 → p ≠ p5 → p ≠ p4 → cf p = 0 := by
  intro p a b c
  simp [cf, a, b, c]

theorem aux (R : Finset (Fin 7 → Bool)) (h0 : p0 ∈ R) (h5 : p5 ∈ R) (h4 : p4 ∈ R) :
    (∑ p ∈ R, cf p) = 1 ∧
      ∀ i, (∑ p ∈ R, cf p * (if p i = true then (1 : ZMod 3) else 0)) =
        (if px i = true then (1 : ZMod 3) else 0) := by
  constructor
  · rw [sum_eq R h0 h5 h4 cf cf_zero]
    decide
  · intro i
    rw [sum_eq R h0 h5 h4 _ (fun p a b c => by rw [cf_zero p a b c, zero_mul])]
    revert i
    decide

theorem mem_filter_any (q : (Fin 7 → Bool) → Prop) (inst : DecidablePred q) (x : Fin 7 → Bool) :
    x ∈ @Finset.filter (Fin 7 → Bool) q inst Finset.univ ↔ q x := by
  simp

end PEqualNP.Outside.L_lib_5192_aux

open PEqualNP.Outside.L_lib_5192_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_5192 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 7, 9, 11, 13, 15, 20, 25, 27, 33, 35, 41, 43, 48, 52, 56, 60, 67, 71, 75, 79, 84, 86, 92, 94, 100, 102, 107, 112, 114, 116, 118, 120, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 3 rel) := by
  intro h
  dsimp only at h
  have h1 := (Finset.ext_iff.mp h px).mpr ((mem_filter_any _ _ px).mpr ⟨cf, aux _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)⟩)
  have hx := (Finset.mem_filter.mp h1).2
  revert hx
  decide
