import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116386_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 7]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [1, 16]⟩, ⟨.and, [10, 17]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_116386_aux

theorem PEqualNP.Outside.L_meta_116386 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18126978 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116386_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116386_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
