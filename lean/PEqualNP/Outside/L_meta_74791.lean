import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74791_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [14, 18]⟩, ⟨.or, [17, 19]⟩, ⟨.not, [20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74791_aux

theorem PEqualNP.Outside.L_meta_74791 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983911 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74791_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74791_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
