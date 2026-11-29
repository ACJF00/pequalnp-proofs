import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74565_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_74565_aux

theorem PEqualNP.Outside.L_meta_74565 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148333 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74565_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74565_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
