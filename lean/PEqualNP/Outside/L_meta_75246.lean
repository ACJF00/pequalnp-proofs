import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75246_aux

def circ : Circuit :=
  ⟨[⟨.not, [8]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [11]⟩, ⟨.not, [16]⟩], 18⟩

end PEqualNP.Outside.L_meta_75246_aux

theorem PEqualNP.Outside.L_meta_75246 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148399 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75246_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75246_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
