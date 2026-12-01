import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116348_aux

def circ : Circuit :=
  ⟨[⟨.not, [9]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_116348_aux

theorem PEqualNP.Outside.L_meta_116348 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17317345 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116348_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116348_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
