import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74383_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [6, 16]⟩, ⟨.or, [10, 19]⟩, ⟨.or, [18, 19]⟩], 21⟩

end PEqualNP.Outside.L_meta_74383_aux

theorem PEqualNP.Outside.L_meta_74383 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873569 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74383_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74383_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
