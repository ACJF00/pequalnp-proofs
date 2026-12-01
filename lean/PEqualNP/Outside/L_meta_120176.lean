import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120176_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [6, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_120176_aux

theorem PEqualNP.Outside.L_meta_120176 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20352099 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120176_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120176_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
