import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70529_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [19, 14]⟩, ⟨.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_70529_aux

theorem PEqualNP.Outside.L_meta_70529 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16225378 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70529_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70529_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
