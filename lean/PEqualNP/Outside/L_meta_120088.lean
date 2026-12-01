import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120088_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [6, 13]⟩, ⟨.not, [10]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [12, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120088_aux

theorem PEqualNP.Outside.L_meta_120088 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18394339 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120088_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120088_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
