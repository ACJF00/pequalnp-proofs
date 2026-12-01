import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120134_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [0, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_120134_aux

theorem PEqualNP.Outside.L_meta_120134 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18400739 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120134_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120134_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
