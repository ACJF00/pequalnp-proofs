import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70557_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 6]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.not, [17]⟩], 18⟩

end PEqualNP.Outside.L_meta_70557_aux

theorem PEqualNP.Outside.L_meta_70557 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16229607 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70557_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70557_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
