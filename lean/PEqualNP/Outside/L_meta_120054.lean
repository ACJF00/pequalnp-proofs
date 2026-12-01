import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120054_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.not, [11]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_120054_aux

theorem PEqualNP.Outside.L_meta_120054 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326759 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120054_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120054_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
