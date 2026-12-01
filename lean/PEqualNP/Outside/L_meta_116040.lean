import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116040_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [11]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [9, 12]⟩, ⟨.not, [15]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [14, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_116040_aux

theorem PEqualNP.Outside.L_meta_116040 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235879 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116040_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116040_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
