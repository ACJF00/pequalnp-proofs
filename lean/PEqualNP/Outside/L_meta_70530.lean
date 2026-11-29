import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70530_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [19, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_70530_aux

theorem PEqualNP.Outside.L_meta_70530 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16225379 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70530_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70530_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
