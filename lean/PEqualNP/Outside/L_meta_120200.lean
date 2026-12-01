import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120200_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_120200_aux

theorem PEqualNP.Outside.L_meta_120200 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20417569 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120200_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120200_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
