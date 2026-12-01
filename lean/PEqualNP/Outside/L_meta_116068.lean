import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116068_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 9]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_116068_aux

theorem PEqualNP.Outside.L_meta_116068 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17046561 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116068_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116068_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
