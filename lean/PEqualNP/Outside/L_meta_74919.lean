import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74919_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [0, 10]⟩, ⟨.not, [14]⟩, ⟨.not, [16]⟩, ⟨.or, [15, 18]⟩, ⟨.and, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74919_aux

theorem PEqualNP.Outside.L_meta_74919 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081059 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74919_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74919_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
