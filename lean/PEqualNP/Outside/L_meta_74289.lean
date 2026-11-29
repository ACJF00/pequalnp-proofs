import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74289_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [3, 15]⟩, ⟨.or, [14, 19]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [1, 21]⟩, ⟨.and, [20, 23]⟩, ⟨.or, [22, 24]⟩], 25⟩

end PEqualNP.Outside.L_meta_74289_aux

theorem PEqualNP.Outside.L_meta_74289 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29087213 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74289_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74289_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
