import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74341_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 7]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [6, 16]⟩, ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_74341_aux

theorem PEqualNP.Outside.L_meta_74341 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32740449 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74341_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74341_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
