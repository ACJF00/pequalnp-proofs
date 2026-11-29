import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70478_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [14, 16]⟩, ⟨.not, [15]⟩, ⟨.and, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_70478_aux

theorem PEqualNP.Outside.L_meta_70478 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096353 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70478_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70478_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
