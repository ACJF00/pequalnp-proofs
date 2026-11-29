import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74585_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [5, 18]⟩, ⟨.or, [9, 19]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [1, 20]⟩, ⟨.or, [11, 21]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [17, 24]⟩], 25⟩

end PEqualNP.Outside.L_meta_74585_aux

theorem PEqualNP.Outside.L_meta_74585 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33213931 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74585_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74585_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
