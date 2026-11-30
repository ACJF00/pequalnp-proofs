import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99089_aux

open PEqualNP.CircuitLowerBounds

def a2 (p q : ℕ) : Gate := ⟨GateOp.and, [p, q]⟩
def o2 (p q : ℕ) : Gate := ⟨GateOp.or, [p, q]⟩
def n1 (p : ℕ) : Gate := ⟨GateOp.not, [p]⟩

def C0 : Circuit :=
  ⟨[a2 2 5, a2 3 5, a2 0 7, a2 1 2, a2 0 3, o2 6 9, a2 2 3, a2 4 12, o2 7 11, a2 4 10,
    o2 14 15, o2 13 16, n1 17], 0⟩

theorem hF : ∀ x : Fin 6 → Bool, (C0.wires (List.ofFn x)).getD 18 false =
    (4222189163200319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide

theorem hG : ∀ x : Fin 6 → Bool, (C0.wires (List.ofFn x)).getD 16 false =
    (18442521884277915840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide

end PEqualNP.Outside.L_meta_99089_aux

open PEqualNP.Outside.L_meta_99089_aux in
theorem PEqualNP.Outside.L_meta_99089 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (4222189163200319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18442521884277915840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨C0, ?_, ?_, ?_, 18, 16, ?_, ?_, hF, hG⟩
  · intro g hg
    simp only [C0, a2, o2, n1, List.mem_cons, List.not_mem_nil] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      first | (subst h; simp) | exact absurd h id
  · decide
  · intro k g hk a ha
    simp only [C0] at hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [a2, o2, n1] at hk <;> subst hk <;> simp at ha <;> omega
  · decide
  · decide
