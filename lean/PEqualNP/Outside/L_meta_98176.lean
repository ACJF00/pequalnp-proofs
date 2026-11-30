import Mathlib.Data.Fintype.BigOperators
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98176_aux

open PEqualNP.CircuitLowerBounds

def C0 : Circuit :=
  ⟨[⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.and, [1, 4]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.or, [9, 12]⟩], 13⟩

set_option maxRecDepth 100000 in
theorem h_eval : ∀ x : Fin 6 → Bool, C0.eval (List.ofFn x) =
    Nat.testBit 18374403540092911274
      (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0) := by
  decide

set_option maxRecDepth 100000 in
theorem h_wire : ∀ x : Fin 6 → Bool, (C0.wires (List.ofFn x)).getD 9 false =
    Nat.testBit 18374403540092911274
      (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 2 then 2 ^ j.val else 0) := by
  decide

theorem h_mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp [C0] at hg
  rcases hg with h | h | h | h | h | h | h | h <;> subst h <;> simp

theorem h_cone : ∃ S : Set ℕ, 9 ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 2) ∧
    (6 ≤ w → ∀ g ∈ C0.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S) := by
  refine ⟨{w | w ∈ [0, 1, 3, 4, 5, 6, 7, 8, 9]}, by decide, ?_⟩
  intro w hw
  simp only [Set.mem_setOf_eq] at hw
  simp only [Set.mem_setOf_eq]
  revert w
  decide

end PEqualNP.Outside.L_meta_98176_aux

open PEqualNP.Outside.L_meta_98176_aux in
theorem PEqualNP.Outside.L_meta_98176 : ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 18374403540092911274 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 2) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 18374403540092911274 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 2 then 2 ^ j.val else 0)) :=
  ⟨C0, 9, h_mono, by decide, h_eval, by decide, h_cone, h_wire⟩
