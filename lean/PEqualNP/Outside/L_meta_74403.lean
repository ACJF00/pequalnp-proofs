import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74403_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74403_aux

theorem PEqualNP.Outside.L_meta_74403 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32875751 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74403_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74403_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
