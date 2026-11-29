import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70481_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [0, 15]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [7, 17]⟩, ⟨.and, [16, 18]⟩, ⟨.not, [19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70481_aux

theorem PEqualNP.Outside.L_meta_70481 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096387 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70481_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70481_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
