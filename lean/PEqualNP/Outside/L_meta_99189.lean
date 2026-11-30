import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99189_aux
open PEqualNP.CircuitLowerBounds

def C : Circuit where
  gates := [⟨.and, [0, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 3]⟩,
    ⟨.or, [4, 10]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [5, 13]⟩,
    ⟨.or, [1, 5]⟩, ⟨.not, [15]⟩, ⟨.and, [3, 17]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [16, 19]⟩,
    ⟨.not, [19]⟩]
  output := 0

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> simp

theorem idx0 : ∀ k (hk : k < C.gates.length), ∀ a ∈ (C.gates[k]).inputs, a < 6 + k := by
  decide

theorem idx : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g h
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact idx0 k hk

set_option maxRecDepth 100000 in
theorem w1 : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD 21 false =
    (35180177727487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem w2 : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD 20 false =
    (18446708892692955136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_99189_aux

open PEqualNP.Outside.L_meta_99189_aux in
theorem PEqualNP.Outside.L_meta_99189 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (35180177727487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446708892692955136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
  ⟨C, fan, by decide, idx, 21, 20, by decide, by decide, w1, w2⟩
