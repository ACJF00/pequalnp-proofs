import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4676_aux

def va : Fin 6 → Bool := ![true, false, false, false, false, false]
def vb : Fin 6 → Bool := ![true, false, false, true, false, false]
def vd : Fin 6 → Bool := ![false, true, false, false, true, false]
def vx : Fin 6 → Bool := ![false, true, false, true, true, false]

theorem hullx (R : Finset (Fin 6 → Bool)) (ha : va ∈ R) (hb : vb ∈ R) (hd : vd ∈ R) :
    ∃ c : (Fin 6 → Bool) → ZMod 3,
      (∑ p ∈ R, c p) = 1 ∧
        ∀ i, (∑ p ∈ R, c p * (if p i then (1 : ZMod 3) else 0)) = (if vx i then 1 else 0) := by
  classical
  have hsum : ∀ g : (Fin 6 → Bool) → ZMod 3,
      ∑ p ∈ R, ((if p = va then (2 : ZMod 3) else 0) + (if p = vb then 1 else 0) +
        (if p = vd then 1 else 0)) * g p = 2 * g va + g vb + g vd := by
    intro g
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', ha, hb, hd,
      ite_true, one_mul]
  refine ⟨fun p => (if p = va then (2 : ZMod 3) else 0) + (if p = vb then 1 else 0) +
        (if p = vd then 1 else 0), ?_, ?_⟩
  · have h1 := hsum (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1]
    decide
  · intro i
    rw [hsum (fun p => if p i then (1 : ZMod 3) else 0)]
    fin_cases i <;> decide

theorem code_a : ((∑ i : Fin 6, if va i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
    ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat)) := by
  simp [Fin.sum_univ_six, va]

theorem code_b : ((∑ i : Fin 6, if vb i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
    ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat)) := by
  simp [Fin.sum_univ_six, vb]

theorem code_d : ((∑ i : Fin 6, if vd i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
    ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat)) := by
  simp [Fin.sum_univ_six, vd]

theorem code_x : ¬ ((∑ i : Fin 6, if vx i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
    ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat)) := by
  simp [Fin.sum_univ_six, vx]

end PEqualNP.Outside.L_lib_4676_aux

open PEqualNP.Outside.L_lib_4676_aux in
theorem PEqualNP.Outside.L_lib_4676 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel) := by
  intro h
  dsimp only at h
  have hx := congrArg (fun s => vx ∈ s) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true] at hx
  apply code_x
  rw [hx]
  apply hullx
  · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, code_a⟩
  · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, code_b⟩
  · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, code_d⟩
