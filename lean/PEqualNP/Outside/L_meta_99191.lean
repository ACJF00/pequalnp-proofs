import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99191_aux

open PEqualNP.CircuitLowerBounds

def A (a b : ℕ) : Gate := ⟨GateOp.and, [a, b]⟩
def O (a b : ℕ) : Gate := ⟨GateOp.or, [a, b]⟩
def N (a : ℕ) : Gate := ⟨GateOp.not, [a]⟩

def C : Circuit :=
  ⟨[A 3 4, A 0 4, A 4 5, O 1 4, A 1 5, O 7 10, A 2 11, A 0 2, A 3 13, N 14, A 5 6,
    O 14 16, A 9 17, O 12 18, O 8 19, N 20], 0⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> simp [A, O, N]

theorem wf : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g h
  have hk : k < 16 := by
    by_contra hc
    rw [List.getElem?_eq_none (by simp [C]; omega)] at h
    cases h
  interval_cases k <;> simp [C] at h <;> subst h <;> simp [A, O, N]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
theorem t1 : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD 21 false =
    (69541415583743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
theorem t2 : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD 19 false =
    (18437948808015937536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide

end PEqualNP.Outside.L_meta_99191_aux

theorem PEqualNP.Outside.L_meta_99191 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (69541415583743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18437948808015937536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
  ⟨PEqualNP.Outside.L_meta_99191_aux.C, PEqualNP.Outside.L_meta_99191_aux.fan, by decide,
    PEqualNP.Outside.L_meta_99191_aux.wf, 21, 19, by decide, by decide,
    PEqualNP.Outside.L_meta_99191_aux.t1, PEqualNP.Outside.L_meta_99191_aux.t2⟩
