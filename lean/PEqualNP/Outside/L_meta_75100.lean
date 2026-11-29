import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75100_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 17]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [16, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_75100_aux

theorem PEqualNP.Outside.L_meta_75100 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33006887 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75100_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75100_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
