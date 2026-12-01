import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120030_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 9]⟩, ⟨.not, [4]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [15, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120030_aux

theorem PEqualNP.Outside.L_meta_120030 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18319426 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120030_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120030_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
