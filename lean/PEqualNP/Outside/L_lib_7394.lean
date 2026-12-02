import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7394_aux

def M : Fin 16 → Fin 15 → Fin 3 :=
  ![![0, 1, 2, 0, 1, 2, 0, 2, 0, 1, 2, 1, 2, 1, 2],
    ![0, 1, 2, 0, 2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 1],
    ![0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 1, 0, 2, 0, 1],
    ![0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2],
    ![0, 1, 2, 1, 0, 2, 0, 2, 1, 2, 1, 0, 2, 0, 2],
    ![0, 1, 0, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1, 0, 2],
    ![0, 1, 2, 1, 2, 0, 1, 0, 2, 1, 2, 1, 2, 0, 1],
    ![0, 1, 2, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 2, 1],
    ![0, 1, 2, 1, 2, 1, 2, 0, 2, 0, 1, 0, 1, 0, 2],
    ![0, 1, 0, 1, 2, 1, 0, 2, 1, 2, 1, 2, 1, 2, 1],
    ![0, 1, 0, 2, 0, 1, 2, 0, 2, 0, 2, 1, 2, 0, 2],
    ![0, 1, 0, 1, 0, 2, 0, 1, 2, 0, 1, 0, 2, 1, 2],
    ![0, 1, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 1, 2, 1],
    ![0, 1, 0, 2, 0, 1, 0, 1, 2, 1, 0, 2, 0, 2, 1],
    ![0, 1, 0, 1, 2, 1, 2, 1, 2, 0, 1, 2, 1, 0, 1],
    ![0, 1, 0, 1, 0, 1, 2, 1, 2, 0, 2, 1, 0, 1, 2]]

def cs (k : Fin 16) (i : ZMod 15) : Fin 3 := M k i

theorem h1 : ∀ k : Fin 16, ∀ i : ZMod 15, cs k i ≠ cs k (i + 1) := by decide

set_option maxRecDepth 100000 in
theorem h2 : ∀ i : ZMod 15,
    (Finset.univ : Finset (Fin 16)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : ∀ i j : ZMod 15, i ≠ j →
    (Finset.univ : Finset (Fin 16)).sum (fun k =>
      (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
      (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0 := by
  decide

end PEqualNP.Outside.L_lib_7394_aux

open PEqualNP.Outside.L_lib_7394_aux in
theorem PEqualNP.Outside.L_lib_7394 : ∃ (n : ℕ) (cs : Fin n → ZMod 15 → Fin 3),
  0 < n ∧
  (∀ k : Fin n, ∀ i : ZMod 15, cs k i ≠ cs k (i + 1)) ∧
  (∀ i : ZMod 15,
    (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
  (∀ i j : ZMod 15, i ≠ j →
    (Finset.univ : Finset (Fin n)).sum (fun k =>
      (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
      (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0) :=
  ⟨16, cs, by decide, h1, h2, h3⟩
