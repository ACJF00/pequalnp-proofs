import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70541_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 8]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [5, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_70541_aux

theorem PEqualNP.Outside.L_meta_70541 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16227555 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70541_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70541_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
