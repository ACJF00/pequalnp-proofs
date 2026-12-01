import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116018_aux

def circ : Circuit :=
  ⟨[⟨.not, [9]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [12, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_116018_aux

theorem PEqualNP.Outside.L_meta_116018 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235617 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116018_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116018_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
