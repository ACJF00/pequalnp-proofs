import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70494_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [0, 18]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [20, 19]⟩], 21⟩

end PEqualNP.Outside.L_meta_70494_aux

theorem PEqualNP.Outside.L_meta_70494 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096485 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70494_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70494_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
