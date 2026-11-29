import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74425_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_74425_aux

theorem PEqualNP.Outside.L_meta_74425 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33004769 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74425_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74425_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
