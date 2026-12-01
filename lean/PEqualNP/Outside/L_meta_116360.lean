import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116360_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_116360_aux

theorem PEqualNP.Outside.L_meta_116360 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17318369 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116360_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116360_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
