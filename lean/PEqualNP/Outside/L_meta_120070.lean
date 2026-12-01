import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120070_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.not, [9]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_120070_aux

theorem PEqualNP.Outside.L_meta_120070 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333153 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120070_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120070_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
