import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74993_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_74993_aux

theorem PEqualNP.Outside.L_meta_74993 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32738401 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74993_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74993_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
