import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120122_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [3, 12]⟩, ⟨.not, [11]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120122_aux

theorem PEqualNP.Outside.L_meta_120122 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398690 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120122_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120122_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
