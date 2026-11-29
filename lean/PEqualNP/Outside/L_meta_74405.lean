import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74405_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 8]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [4, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_74405_aux

theorem PEqualNP.Outside.L_meta_74405 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32877799 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74405_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74405_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
