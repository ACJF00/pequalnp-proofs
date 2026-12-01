import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120140_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [0]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [13, 16]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120140_aux

theorem PEqualNP.Outside.L_meta_120140 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400783 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120140_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120140_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
