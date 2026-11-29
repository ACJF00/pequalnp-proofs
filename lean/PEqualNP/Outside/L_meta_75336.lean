import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75336_aux

def circ : Circuit :=
  ⟨[⟨.and, [8, 9]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [2, 11]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [6, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_75336_aux

theorem PEqualNP.Outside.L_meta_75336 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33533155 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75336_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75336_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
